module

public import GITheory.Group.Ree.Action.Flag.Fixed

@[expose] public section

/-!
# The triangular subgroup of the small Ree group

The top left entry is removed by a torus element. Three further entries
determine a unique translation. After dividing by it, the initial frame
is trivial, so the cyclicity argument determines the whole matrix.
-/

namespace GI.Ree.Flag

open Matrix

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

theorem first_ne_zero (g : group π) (hg : g.val.val.IsUpperTriangular) :
    g.val.val 0 0 ≠ 0 := by
  intro h
  have he : ((g⁻¹).val.val * g.val.val) 0 0 = 1 := by
    change (g⁻¹ * g).val.val 0 0 = 1
    rw [inv_mul_cancel]
    exact Matrix.one_apply_eq _
  apply one_ne_zero (α := F)
  rw [← he,Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro i _
  rcases eq_or_ne i 0 with rfl|hi
  · rw [h,mul_zero]
  rw [hg (show (0 : Fin 7) < i by omega),mul_zero]

theorem normalize (g : group π) (hg : g.val.val.IsUpperTriangular) :
    ∃ t : Fˣ, (diagonal π t * g).val.val.IsUpperTriangular ∧
      (diagonal π t * g).val.val 0 0 = 1 := by
  let a := g.val.val 0 0
  have ha : a ≠ 0 := first_ne_zero g hg
  let t := Units.mk0 (π.symm (a⁻¹)) (by simp [ha])
  have ht : π t.val = a⁻¹ := π.apply_symm_apply _
  refine ⟨t,?_,?_⟩
  · change (D π t * g.val.val).IsUpperTriangular
    exact (Matrix.blockTriangular_diagonal _).mul hg
  change (D π t * g.val.val) 0 0 = 1
  rw [D,Matrix.diagonal_mul]
  exact (congrArg (· * a) ht).trans (inv_mul_cancel₀ ha)

theorem shift_match (π : F ≃+* F) {M : Mat F} (h : M 0 0 = 1) :
    ∃ x y z, ∀ j : Fin 7, j ≤ 3 → M 0 j = (shift π x y z).val.val 0 j := by
  refine ⟨π.symm (M 0 1),π.symm (-M 0 2),π.symm (M 0 1 * (-M 0 2) - M 0 3),?_⟩
  intro j hj
  rw [shift_matrix]
  fin_cases j <;> first | contradiction | simp [h]

variable [Finite F] (hπ : Twist π)

include hπ in
theorem one_of_first (g : group π) (hg : g.val.val.IsUpperTriangular)
    (h : ∀ j : Fin 7, j ≤ 3 → g.val.val 0 j = (1 : Mat F) 0 j) : g = 1 := by
  obtain ⟨h₀,h₁⟩ := (frame hπ g).first (h 0 (by decide)) (h 1 (by decide))
    (h 2 (by decide)) (h 3 le_rfl) (hg (show (0 : Fin 7) < 1 by decide))
  exact fixed_eq_one hπ g ⟨hg,h₀,h₁⟩

theorem normalized_mem (g : group π) (hg : g.val.val.IsUpperTriangular)
    (h : g.val.val 0 0 = 1) : g ∈ U hπ := by
  obtain ⟨x,y,z,he⟩ := shift_match π h
  let u := shift π x y z
  have hu : u ∈ U hπ := shift_mem_U hπ x y z
  have hi := upper_U hπ ((U hπ).inv_mem hu)
  have hm : g * u⁻¹ = 1 := by
    apply one_of_first hπ _ (hg.mul hi)
    intro j hj
    have hh := first_product he hi j hj
    change (g * u⁻¹).val.val 0 j = (u * u⁻¹).val.val 0 j at hh
    rw [mul_inv_cancel] at hh
    exact hh
  rwa [mul_inv_eq_one.mp hm]

theorem upper_mem (g : group π) (hg : g.val.val.IsUpperTriangular) :
    g ∈ U hπ ⊔ H π := by
  obtain ⟨t,hu,he⟩ := normalize g hg
  have hd : diagonal π t ∈ U hπ ⊔ H π := Subgroup.mem_sup_right (diagonal_mem_H _ _)
  have hm : diagonal π t * g ∈ U hπ ⊔ H π := Subgroup.mem_sup_left (normalized_mem hπ _ hu he)
  simpa using (U hπ ⊔ H π).mul_mem ((U hπ ⊔ H π).inv_mem hd) hm

end GI.Ree.Flag
