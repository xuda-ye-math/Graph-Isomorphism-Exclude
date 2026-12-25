module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Table
public import GIReduce.Bound.Ordinary.TopPrincipal.Fourth.Stabilizer
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Scale

@[expose] public section

/-!
# Quartic work for the homogeneous leaf

The table has at most the eighth power of the normalized dimension
many cells. Count one further copy of the local allowance for setup.
The ordinary table service keeps its original short request bound.
-/

namespace GI.Faithful.Ordinary.TopPrincipal.Quartic

open GI.Bound GI.Tables GI.Vector.Affine.Frame.Coordinate GI.Quartic

def cellWork (u : Monomial) :=
  ((Monomial.mk 0 17).product (Fourth.lifted u)).plus ⟨0,688⟩

def leafWork (r : Rates) (a : ℕ) (u : Monomial) :=
  (cellWork u).plus (Fourth.tableWork r a)

variable {d p a ℓ k : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d} {F : Frame j} {hd : 5 ≤ d}
    {q : Rules} {r : Rates} {u : Monomial}
    (hz : N.Bounds (j.single hd).measure) (hm : N.dimension ≤ j.measure^2)
    (L : LocalTable N ℓ k) (x : N.VectorPair)

include hm in
theorem weight_bound : N.action.weight ≤ j.measure ^ 2 := by
  rw [N.dimension_eq] at hm
  exact N.action.weight_le.trans hm

set_option exponentiation.threshold 1536 in
include hz hm in
theorem cell_bound (hb : localBudget N.action.weight ℓ k ≤ u.eval (workScale d) j.measure) :
    Fourth.fee L.engine x ≤ (cellWork u).eval (workScale d) j.measure := by
  have h₂ := (by decide : 2 ≤ 16).trans j.min_measure
  have ha : localBudget N.action.weight ℓ k + L.plan.chart.allowance ≤
      (Fourth.lifted u).eval (workScale d) j.measure := by
    apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
    apply Nat.add_le_add hb
    rw [Monomial.eval,pow_zero,one_mul]
    exact Fourth.allowance_le hz hm L.plan.chart
  have hc : L.engine.calls ≤ j.measure ^ 16 :=
    L.calls.trans ((Nat.pow_le_pow_left (weight_bound hm) 8).trans_eq (pow_mul _ 2 8).symm)
  have h := Nat.add_le_add L.engine.limit (L.engine.entryWork_bound x)
  rw [Nat.add_comm _ (L.engine.calls * _),← Nat.succ_mul] at h
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
  rw [Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  apply Nat.add_le_add _ (Fourth.structureCharge_le hz hm L.engine)
  exact h.trans (Nat.mul_le_mul (Size.plus h₂ hc
    (Size.one ((by decide : 1 ≤ 2).trans h₂))) ha)

variable [DecidableEq P] (hg : GammaHat d N.G)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog) (hs : N.action.Simple)
    (U : Matching.Support q r (Matching.extent a) j) (T : Tables.Reduction r d)
    (f : ∀ z : F.Request q, z.val.Reply)

theorem leaf_priced (hp : T.Priced)
    (hb : localBudget N.action.weight ℓ k ≤ u.eval (workScale d) j.measure) :
    (Fourth.run hg hz hm ht hs U T L.engine x).localCost f ≤
      (leafWork r a u).eval (workScale d) j.measure ∧
    ((Fourth.run hg hz hm ht hs U T L.engine x).requests f).length ≤
      (Fourth.calls r a).eval (Scales.mk d).P j.measure := by
  obtain ⟨hw,hc,_⟩ := Table.priced T (Fourth.limits hz hm L.engine x hg ht U) f hd hp
  have he := Fourth.measure hz hm L.engine x hg a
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

end GI.Faithful.Ordinary.TopPrincipal.Quartic
