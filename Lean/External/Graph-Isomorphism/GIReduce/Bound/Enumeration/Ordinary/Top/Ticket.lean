module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Uniform
public import GIReduce.Vector.Affine.Quartic.Ticket

@[expose] public section

/-!
# Principal transport for a top ticket

The local engine is shared with the relative solver. The ticket
supplies the stronger dimension estimate at the root. The incoming
table rate and both bounds on outgoing requests are unchanged.
-/

noncomputable section

namespace GI.Faithful.Ordinary.TopPrincipal.Enumeration

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate GI.Enumeration

section Cells

def leafWork (r : Rates) (a : ℕ) (u : Monomial) :=
  (Fourth.localWork (Fourth.lifted u)).plus (Fourth.tableWork r a)

variable {d p a b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {q : Rules} {r : Rates} {u : Monomial}
    (hz : N.Bounds (j.single hd).measure) (hm : N.dimension ≤ j.measure^2)
    (L : Engine N b) (x : N.VectorPair)

set_option exponentiation.threshold 1536 in
include hz hm in
theorem cell_bound (hb : b ≤ (Fourth.lifted u).eval (workScale d) j.measure) :
    Fourth.fee L x ≤ (Fourth.localWork (Fourth.lifted u)).eval (workScale d) j.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have hc := Fourth.calls_le hm L
  have h := Nat.add_le_add L.limit (L.entryWork_bound x)
  rw [Nat.add_comm _ (L.calls * _),← Nat.succ_mul] at h
  rw [Fourth.localWork]
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  rw [Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  apply Nat.add_le_add _ (Fourth.structureCharge_le hz hm L)
  exact h.trans (Nat.mul_le_mul (Size.plus h₂ hc
    (Size.one ((by decide : 1 ≤ 2).trans h₂))) hb)

variable [DecidableEq P] (hg : GammaHat d N.G)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog) (hs : N.action.Simple)
    (U : Matching.Support q r (Matching.extent a) j) (T : Tables.Reduction r d)
    (f : ∀ z : F.Request q, z.val.Reply)

theorem leaf_priced (hp : T.Priced)
    (hb : b ≤ (Fourth.lifted u).eval (workScale d) j.measure) :
    (Fourth.run hg hz hm ht hs U T L x).localCost f ≤
      (leafWork r a u).eval (workScale d) j.measure ∧
    ((Fourth.run hg hz hm ht hs U T L x).requests f).length ≤
      (Fourth.calls r a).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc,_⟩ := Table.priced T (Fourth.limits hz hm L x hg ht U) f hd hp
  have he := Fourth.measure hz hm L x hg a
  simp only [Fourth.run,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (work_pos d)
      ((by decide : 2 ≤ 16).trans j.min_measure))
    apply Nat.add_le_add (cell_bound hz hm L x hb)
    apply le_trans _ (old_eval_le hd _ _)
    rw [Fourth.tableWork,Monomial.substitute_eval]
    exact hw.trans (Monomial.mono_size _ _ (he.trans
      ((Matching.packet (Matching.extent a)).work_eval (sc := Scales.mk d)
        ((by decide : 2 ≤ 5).trans hd) _)))
  rw [Fourth.calls,Monomial.substitute_eval]
  exact hc.trans (Monomial.mono_size _ _ he)

end Cells

open GI.Bound GI.Tables Elementary Frame.Raised.TopService GI.Enumeration

variable {d p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {F : Frame j} {hd : 5 ≤ d} {q : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support q r Available.extent j) (T : Tables.Reduction r d)
    (D : GI.Vector.Affine.Frame.Chief.Descent N) (x : N.VectorPair)
    (A : Last F q D.last)

variable (f : F.ShortAnswers q)

theorem priced {u v : Monomial} (hp : T.Priced)
    (hA : ∀ y, (A y).localCost f ≤ u.eval (workScale d) j.measure ∧
      ((A y).requests f).length ≤ v.eval (Scales.mk d).P j.measure) :
    (Quartic.run hg hz ht H T D x A).localCost f ≤ (Quartic.work r u).eval (workScale d) j.measure ∧
    ((Quartic.run hg hz ht H T D x A).requests f).length ≤
      (principalCalls r v).eval (Scales.mk d).P j.measure := by
  let w := D.last.batch x.source x.target
  let M := (w.substitute A).run f
  obtain ⟨hw,hc,_⟩ := D.last.batch_bound x.source x.target (Query.induced A f) hz
  have hw' := (Query.map_sum_le (w.requests (Query.induced A f))
    (fun y => (A y).localCost f) _ (fun y _ => (hA y).1)).trans
    (Nat.mul_le_mul_right _ (hc.trans (multiplicity_bound hz (workScale d))))
  have hc' := (Query.flatMap_length_le (w.requests (Query.induced A f))
    (fun y => (A y).requests f) _ (fun y _ => (hA y).2)).trans
    (Nat.mul_le_mul_right _ (hc.trans (multiplicity_bound hz (Scales.mk d).P)))
  obtain ⟨htw,htc⟩ := finish_priced hg hz ht H T D.last M f hp
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  simp only [Quartic.run,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil,List.length_append]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
    apply Nat.add_le_add ((Quartic.setup_bound hz D).trans (old_eval_le hd _ _))
    apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
    rw [Monomial.product_eval,Query.localCost_substitute,Nat.eq_zero_of_le_zero hw,zero_add]
    exact Nat.add_le_add hw' (htw.trans (old_eval_le hd _ _))
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos h₂)
  rw [Monomial.product_eval,Query.requests_substitute]
  exact Nat.add_le_add hc' htc

end GI.Faithful.Ordinary.TopPrincipal.Enumeration

namespace GI.Faithful.Ordinary.Elementary.Completion.Ticket

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate TopPrincipal
open Frame.Raised.TopService
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d a k : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Ordinary.Frame j}
    {q : Rules} {r : Rates}

variable {β : ℕ} [GI.Enumeration.Cells β]

def enumerationWork (r : Rates) (a : ℕ) :=
  TopPrincipal.Quartic.work r (TopPrincipal.Enumeration.leafWork r a (GI.Enumeration.cellPrice 2))

variable (he : F.Exact) (H : Matching.Support q r Available.extent j)
    (U : Matching.Support q r (Matching.extent a) j) (T : Tables.Reduction r d)
    (main : GI.CFSG.Factors)

def enumerationLeaf (x : Call F hd k) (t : Top x) (hn : 0 < t.frame.dimension) :
    Last F q (chiefResult x t hn).last :=
  let D := chiefResult x t hn
  let C := D.last
  let hg := C.group_bound t.bounded
  let h := x.request.task.top_input F t x.request.large
  let L := D.series.enumerationTable hd main
  Fourth.run hg (C.bounds h.1) (child_dimension x t C)
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple U T L

def enumeration : Principal F hd q k :=
  fun x t y =>
    let h := x.request.task.top_input F t x.request.large
    TopPrincipal.Quartic.run t.bounded h.1 (x.request.task.top_size F he)
      H T (chiefResult x t y.positive) y (enumerationLeaf he U T main x t y.positive)

theorem enumeration_correct (hT : T.Correct) (hp : T.Priced)
    (x : Call F hd k) (t : Top x) (y : t.frame.VectorPair) (f : F.ShortAnswers q)
    (hf : Frame.ValidShort f (enumeration he H U T main x t y)) :
    y.Good ((enumeration he H U T main x t y).run f) := by
  let D := chiefResult x t y.positive
  let C := D.last
  let h := x.request.task.top_input F t x.request.large
  apply TopPrincipal.Quartic.correct t.bounded h.1 (x.request.task.top_size F he)
    H T D y (enumerationLeaf he U T main x t y.positive) f h.2.1 hT hp _ hf
  exact fun z => Fourth.correct (C.group_bound t.bounded) (C.bounds h.1)
    (child_dimension x t C) (C.order_bound.trans (x.request.task.top_size F he))
    C.simple U T (D.series.enumerationTable hd main) z f hT hp

theorem enumeration_confined (x : Call F hd k) (t : Top x) (y : t.frame.VectorPair) :
    Confined (enumeration he H U T main x t y) := by
  let D := chiefResult x t y.positive
  let C := D.last
  let h := x.request.task.top_input F t x.request.large
  apply TopPrincipal.Quartic.confined t.bounded h.1 (x.request.task.top_size F he)
    H T D y (enumerationLeaf he U T main x t y.positive)
  exact fun z => Confined.coordinate T (C.group_bound t.bounded) (C.bounds h.1)
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple
    (child_dimension x t C) U (D.series.enumerationTable hd main) z

set_option exponentiation.threshold 1536 in
theorem enumeration_priced (hp : T.Priced)
    (x : Call F hd k) (t : Top x) (y : t.frame.VectorPair) (f : F.ShortAnswers q) :
    (enumeration he H U T main x t y).localCost f ≤
      (enumerationWork r a).eval (GI.Enumeration.workScale d) j.measure ∧
    ((enumeration he H U T main x t y).requests f).length ≤
      (quarticCalls r a).eval (Scales.mk d).P j.measure := by
  let D := chiefResult x t y.positive
  let C := D.last
  let hg := C.group_bound t.bounded
  let h := x.request.task.top_input F t x.request.large
  have hm := child_dimension x t C
  let E := D.series.enumerationTable hd main
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have hb : GI.Enumeration.cellLimit β d C.child.dimension + E.chart.allowance ≤
      (Fourth.lifted (GI.Enumeration.cellPrice 2)).eval (GI.Enumeration.workScale d) j.measure := by
    apply le_trans _ (Monomial.plus_eval _ _ (GI.Enumeration.work_pos d) h₂)
    refine Nat.add_le_add (GI.Enumeration.cellLimit_le h₂ hm) ?_
    rw [Monomial.eval,pow_zero,one_mul]
    exact Fourth.allowance_le (C.bounds h.1) hm E.chart
  apply TopPrincipal.Enumeration.priced (u := TopPrincipal.Enumeration.leafWork r a (GI.Enumeration.cellPrice 2))
    (v := Fourth.calls r a) t.bounded h.1 (x.request.task.top_size F he)
    H T D y (enumerationLeaf he U T main x t y.positive) f hp
  exact fun z => TopPrincipal.Enumeration.leaf_priced (C.bounds h.1) hm
    (D.series.enumerationTable hd main) z hg
    (C.order_bound.trans (x.request.task.top_size F he)) C.simple U T f hp hb

end GI.Faithful.Ordinary.Elementary.Completion.Ticket
