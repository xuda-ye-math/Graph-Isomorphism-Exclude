module

public import GIReduce.Vector.Execution.Products
public import GIReduce.Position.Batches.TestBasis

@[expose] public section

/-!
# Lift generators for the test algebra

Keep both directions of a generating list for the test subgroup.
The defect of a product is an induced unit, so multiplying by the
induced inverse puts the chosen lift of the product in the span.
This avoids enumerating the elements of any test subgroup.
-/

noncomputable section

namespace GI.Position.Batches.Context.Corrections

open GI.FiniteAlgebra Module

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {D : Context F H V C} {U : Submodule F V} {M : Subgroup H}
  (E : D.Corrections M U) (A : Submodule F (RowEnd F U))
  (ha : (induced C U).toSubmodule ≤ A) (hm : A * A ≤ A)

include ha hm in
theorem product_lift {g h : D.batchGroup M U} (hg : (E.lift g).val ∈ A)
    (hh : (E.lift h).val ∈ A) : (E.lift (g*h)).val ∈ A := by
  obtain ⟨a,he⟩ := E.lift_mul g h
  have h₁ := hm (Submodule.mul_mem_mul hg hh)
  have h₂ : (a⁻¹.val : RowEnd F U) ∈ A := ha a⁻¹.val.property
  have h₃ := hm (Submodule.mul_mem_mul h₁ h₂)
  rw [he,mul_assoc,← Subalgebra.coe_mul,Units.mul_inv,Subalgebra.coe_one,mul_one] at h₃
  exact h₃

variable (gs : List (D.batchGroup M U)) {L : Subgroup (D.batchGroup M U)}
  (hg : listGroup gs = L)

def signedRows := gs.flatMap fun g => [(E.lift g).val, (E.lift g⁻¹).val]

theorem signedRows_length : (E.signedRows gs).length = 2*gs.length := by
  induction gs with
  | nil => rfl
  | cons x xs ih =>
    simp only [signedRows,List.flatMap_cons,List.length_append,List.length_cons,
      List.length_nil] at *
    omega

include ha hm hg in
theorem signed_le (h : rowSpan F (E.signedRows gs) ≤ A) :
    (E.testAlgebra L).toSubmodule ≤ A := by
  have hl (g : D.batchGroup M U) (h₁ : g ∈ L) :
      (E.lift g).val ∈ A ∧ (E.lift g⁻¹).val ∈ A := by
    rw [← hg] at h₁
    induction h₁ using Subgroup.closure_induction with
    | mem x hx =>
      exact ⟨h (row_mem (List.mem_flatMap.mpr ⟨x,hx,by simp⟩)),
        h (row_mem (List.mem_flatMap.mpr ⟨x,hx,by simp⟩))⟩
    | one =>
      rw [inv_one,E.lift_one,Units.val_one]
      exact ⟨ha (induced C U).one_mem,ha (induced C U).one_mem⟩
    | mul x y _ _ ihx ihy =>
      rw [mul_inv_rev]
      exact ⟨E.product_lift A ha hm ihx.1 ihy.1,E.product_lift A ha hm ihy.2 ihx.2⟩
    | inv x _ ih => simpa only [inv_inv] using ih.symm
  rw [E.testAlgebra_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg',a,ha',rfl⟩
  exact hm (Submodule.mul_mem_mul (hl g hg').1 (ha ha'))

include hg in
theorem signedRows_le : rowSpan F (E.signedRows gs) ≤ (E.testAlgebra L).toSubmodule := by
  apply Submodule.span_le.mpr
  intro z hz
  obtain ⟨g,hg',he⟩ := List.mem_flatMap.mp hz
  have h : g ∈ L := hg ▸ (show g ∈ listGroup gs from Subgroup.subset_closure hg')
  simp only [List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl
  · exact E.lift_mem h
  · exact E.lift_mem (L.inv_mem h)

end GI.Position.Batches.Context.Corrections
