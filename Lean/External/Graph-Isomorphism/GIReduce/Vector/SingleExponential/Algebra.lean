module

public import GIReduce.Position.Batches.Issued
public import GIReduce.Algebra.Finite.Scalar.Closure
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-!
# The coefficient algebra of a generated row kernel

Include both signs of the given subgroup generators. In the saturated
span, a coefficient defect in a product of two corrected lifts can be
absorbed on the right. This produces precisely the algebra generated
by all subgroup elements, without a list of those elements.
-/

noncomputable section

namespace GI.Position.Batches.Context.Corrections

open GI.FiniteAlgebra Module

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    {D : Context F H V C} {U : Submodule F V} {M : Subgroup H}
    (E : D.Corrections M U) (xs : List (D.batchGroup M U))

def signs := xs ++ xs.map (·⁻¹)

variable (A : List (RowEnd F U)) (hA : rowSpan F A = (induced C U).toSubmodule)

def seeds := A ++ (signs xs).map (fun g => (E.lift g).val)

theorem signs_mem {g : D.batchGroup M U} (h : g ∈ signs xs) : g ∈ listGroup xs := by
  rcases List.mem_append.mp h with h | h
  · exact Subgroup.subset_closure h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  exact Subgroup.inv_mem _ (Subgroup.subset_closure hu)

include hA in
theorem seeds_mem {x : RowEnd F U} (h : x ∈ E.seeds xs A) :
    x ∈ E.testAlgebra (listGroup xs) := by
  rcases List.mem_append.mp h with h | h
  · exact E.induced_le _ (hA.le (row_mem h))
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
  exact E.lift_mem (signs_mem xs hg)

variable (W : Submodule F (RowEnd F U)) (one : (1 : RowEnd F U) ∈ W)
    (stable : ∀ x ∈ E.seeds xs A, ∀ y ∈ W, x * y ∈ W)

include hA one stable in
theorem generated_le : (E.testAlgebra (listGroup xs)).toSubmodule ≤ W := by
  have base : (induced C U).toSubmodule ≤ W := by
    rw [← hA]
    apply Submodule.span_le.mpr
    intro x hx
    exact (mul_one x) ▸ stable x (List.mem_append_left _ hx) 1 one
  let P := fun g : D.batchGroup M U => ∀ a ∈ induced C U, (E.lift g).val * a ∈ W
  have step (g : D.batchGroup M U) (hg : g ∈ signs xs) (h : D.batchGroup M U)
      (ih : P h) : P (g*h) := by
    obtain ⟨d,hd⟩ := E.lift_mul g h
    rintro a ha
    let v : induced C U := (↑d⁻¹ : induced C U) * ⟨a,ha⟩
    have e := stable (E.lift g).val
      (List.mem_append_right _ (List.mem_map.mpr ⟨g,hg,rfl⟩)) _ (ih v v.property)
    rw [← mul_assoc,hd,mul_assoc,← Subalgebra.coe_mul] at e
    have hv : (d : induced C U) * v = ⟨a,ha⟩ := by
      rw [show v = (↑d⁻¹ : induced C U) * ⟨a,ha⟩ from rfl,← mul_assoc,Units.mul_inv,one_mul]
    rw [hv] at e
    exact e
  rw [E.testAlgebra_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,a,ha,rfl⟩
  have h : P g := by
    induction hg using Subgroup.closure_induction_left with
    | one =>
      intro a ha
      rw [E.lift_one,Units.val_one,one_mul]
      exact base ha
    | mul_left x hx y _ ih => exact step x (List.mem_append_left _ hx) y ih
    | inv_mul_cancel x hx y _ ih =>
      exact step x⁻¹ (List.mem_append_right _ (List.mem_map.mpr ⟨x,hx,rfl⟩)) y ih
  exact h a ha

variable [DecidableEq F] (c : Coordinates F (RowEnd F U))

def saturated := saturate c.tests ((E.seeds xs A).map (LinearMap.mulLeft F)) [1] c.tests.length

include hA in
theorem saturated_span [FiniteDimensional F (RowEnd F U)] :
    rowSpan F (E.saturated xs A c) = (E.testAlgebra (listGroup xs)).toSubmodule := by
  let ops := (E.seeds xs A).map (LinearMap.mulLeft F)
  apply le_antisymm
  · apply saturate_le _ _ _ c.separates
    · apply Submodule.span_le.mpr
      intro x hx
      have h : x = 1 := List.mem_singleton.mp hx
      exact h.symm ▸ (E.testAlgebra _).one_mem
    · intro f hf
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hf
      rintro _ ⟨v,hv,rfl⟩
      exact (E.testAlgebra _).mul_mem (E.seeds_mem xs A hA hx) hv
  · apply E.generated_le xs A hA
    · exact saturate_contains c.tests ops [1] c.separates c.tests.length
        (row_mem (List.mem_singleton.mpr rfl))
    · intro x hx y hy
      exact saturate_stable c.tests ops [1] c.separates (LinearMap.mulLeft F x)
        (List.mem_map.mpr ⟨x,hx,rfl⟩) ⟨y,hy,rfl⟩

end GI.Position.Batches.Context.Corrections
