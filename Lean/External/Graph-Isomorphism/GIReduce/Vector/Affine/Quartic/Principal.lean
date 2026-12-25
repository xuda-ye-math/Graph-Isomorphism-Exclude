module

public import GIReduce.Vector.Affine.Quartic.Charge
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Raised.TopService.Tables
public import GIReduce.Bound.Ordinary.Enlarge.QuarticTop.Scale

@[expose] public section

/-!
# One ambient table after all chief restrictions

Only the final subgroup receives homogeneous vector questions. For each
pair of cosets the projection is taken along the composite restriction.
The compatibility test then assembles the answers on the original frame.
-/

noncomputable section

namespace GI.Faithful.Ordinary.TopPrincipal.Quartic

open GI.Bound GI.Tables Elementary Frame.Raised.TopService GI.Quartic

variable {d p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {j : Internal d}
    {F : Frame j} {hd : 5 ≤ d} {q : Rules} {r : Rates}
    (hg : GammaHat d N.G) (hz : N.Bounds (j.single hd).measure)
    (ht : Nat.clog 2 (Nat.card N.G) ≤ F.topLog)
    (H : Matching.Support q r Available.extent j) (T : Tables.Reduction r d)
    (D : GI.Vector.Affine.Frame.Chief.Descent N) (x : N.VectorPair)
    (A : Last F q D.last)

def run : F.ShortProgram q N.Raw :=
  .charge (D.charge + D.last.gridCharge (j.single hd).measure) <|
    ((D.last.batch x.source x.target).substitute A).bind fun M =>
      (finish hg hz ht H T D.last M).bind fun z => .done z.data

theorem confined (ha : ∀ y, Confined (A y)) : Confined (run hg hz ht H T D x A) := by
  unfold run
  rw [Confined]
  apply Confined.bind (Confined.substitute _ ha)
  exact fun M => (Confined.grid T hg hz ht H _ M).bind (fun _ => True.intro)

variable (f : F.ShortAnswers q)

theorem correct (hs : N.action.Simple) (hT : T.Correct) (hp : T.Priced)
    (hA : ∀ y, Frame.ValidShort f (A y) → y.Good ((A y).run f))
    (hf : Frame.ValidShort f (run hg hz ht H T D x A)) :
    x.Good ((run hg hz ht H T D x A).run f) := by
  let C := D.last
  simp only [Frame.ValidShort,run,Query.requests,Query.requests_bind,List.append_nil] at hf
  have hm : C.GoodGrid x.source x.target (((C.batch x.source x.target).substitute A).run f) := by
    rw [Query.run_substitute]
    apply C.batch_exact
    intro y hy
    exact hA y fun u hu => hf u (List.mem_append_left _ (by
      rw [Query.requests_substitute]
      exact List.mem_flatMap.mpr ⟨y,hy,hu⟩))
  simp only [run,Query.run,Query.run_bind]
  exact finish_good hg hz ht H T C _ f hT hp hs x hm
    (fun u hu => hf u (List.mem_append_right _ hu))

theorem priced {u v : Monomial} (hp : T.Priced)
    (hA : ∀ y, (A y).localCost f ≤ u.eval (workScale d) j.measure ∧
      ((A y).requests f).length ≤ v.eval (Scales.mk d).P j.measure) :
    (run hg hz ht H T D x A).localCost f ≤ (work r u).eval (workScale d) j.measure ∧
    ((run hg hz ht H T D x A).requests f).length ≤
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
  simp only [run,Query.localCost,Query.localCost_bind,Nat.add_zero,
    Query.requests,Query.requests_bind,List.append_nil,List.length_append]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
    apply Nat.add_le_add ((setup_bound hz D).trans (old_eval_le hd _ _))
    apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) h₂)
    rw [Monomial.product_eval,Query.localCost_substitute,Nat.eq_zero_of_le_zero hw,zero_add]
    exact Nat.add_le_add hw' (htw.trans (old_eval_le hd _ _))
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos h₂)
  rw [Monomial.product_eval,Query.requests_substitute]
  exact Nat.add_le_add hc' htc

end GI.Faithful.Ordinary.TopPrincipal.Quartic
