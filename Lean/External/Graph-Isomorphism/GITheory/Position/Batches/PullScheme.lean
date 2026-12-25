module

public import GITheory.Position.Batches.Scheme
public import GITheory.Position.Batches.PullExtra

@[expose] public section

/-!
# Transport of the two test schemes

Watched positions impose no local constraint. Conjugation of an outer
permutation preserves precisely these equations, while the marked set
and one extra local coordinate use full trivial fixation.
-/

namespace GI.Position.Batches

open WreathAction BudgetTest

universe v

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {G X : Type v} [Group G] [DecidableEq X] {w : H →* Wreath G X}
  {B B' : Finset X} {D : Context F H V C} {U W : Submodule F V}
  {z : H} {c : Cˣ} {t : ℕ} (hz : (subsets w).act B z = B')

omit [DecidableEq X] in
theorem conjugate_budget (I A J : Finset B) (g : D.batchGroup (withinBatch w B') W)
    (hg : g ∈ test (D.batchMap W (trim w B')) (I.map (relabel hz).toEmbedding)
      (A.map (relabel hz).toEmbedding) (J.map (relabel hz).toEmbedding)) :
    z*g.val*z⁻¹ ∈ withinBatch w B ∧
    ∀ h : z*g.val*z⁻¹ ∈ D.batchGroup (withinBatch w B) U,
      ⟨z*g.val*z⁻¹,h⟩ ∈ test (D.batchMap U (trim w B)) I A J := by
  refine ⟨conjugate_within hz g.property.1, fun h =>
    ⟨(conjugate_locked hz I g hg.1).2 h, (conjugate_locked hz A g hg.2.1).2 h,
      (mem_watch _).mpr ?_⟩⟩
  intro i hi
  have he : (w g.val).outer ((w z).outer⁻¹ i.val) = (w z).outer⁻¹ i.val :=
    congrArg Subtype.val ((mem_watch _).mp hg.2.2 (relabel hz i) (Finset.mem_map.mpr ⟨i,hi,rfl⟩))
  apply Subtype.ext
  change (w (z*g.val*z⁻¹)).outer i.val = i.val
  rw [map_mul,map_inv,map_mul,Wreath.mul_outer,Wreath.mul_outer,Wreath.inv_outer,
    Equiv.Perm.mul_apply,Equiv.Perm.mul_apply,he,Equiv.Perm.inv_def,Equiv.apply_symm_apply]

namespace Context.Corrections

theorem pull_for (E : D.Corrections (withinBatch w B) U)
    (E' : D.Corrections (withinBatch w B') W)
    (hz : (subsets w).act B z = B') (he : U.map (D.move z c).toLinearMap = W)
    (s : Scheme) {a : RowEnd F W} (ha : a ∈ E'.extraFor (trim w B') t s) :
    pull he a ∈ E.extraFor (trim w B) t s := by
  cases s with
  | full => exact E.pull_extra E' hz he ha
  | budget =>
    apply (E.mem_extraFor _ _ _ _).mpr
    rintro _ ⟨I,hi,ht,A,J,hu,hj,rfl⟩
    let f := (relabel hz).toEmbedding
    let L' := test (D.batchMap W (trim w B')) (I.map f) (A.map f) (J.map f)
    have hL : L' ∈ tests (D := D) (U := W) (trim w B') t .budget := by
      refine ⟨I.map f,hi.map,by rw [Finset.card_map]; exact ht,A.map f,J.map f,?_,?_,rfl⟩
      · rw [Finset.card_map]
        exact hu
      · rw [Finset.card_map, ← Nat.card_congr (relabel hz)]
        exact hj
    exact E.pull_test E' _ L' he (conjugate_budget hz I A J)
      (E'.test_le _ _ _ _ hL ha)

end Context.Corrections
end GI.Position.Batches
