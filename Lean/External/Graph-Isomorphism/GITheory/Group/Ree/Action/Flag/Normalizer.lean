module

public import GITheory.Group.Ree.Action.Flag.Upper
public import GITheory.Group.Ree.Action.Weights.Centralizer

@[expose] public section

/-!
# The normalizer of the Ree translation group

The first root element is regular unipotent. Any normalizer element
intertwines its displacement with another strictly upper triangular
matrix and is therefore upper triangular itself. The same flag
calculation determines the centralizer of the split torus once the
seven torus weights are distinct.
-/

namespace GI.Ree

open Matrix

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F} (hπ : Twist π)

theorem strict_of_mem_U (g : group π) (hg : g ∈ U hπ) : Flag.Strict (g.val.val - 1) := by
  intro i j hj
  rw [Matrix.sub_apply]
  rcases lt_or_eq_of_le hj with h|rfl
  · rw [upper_U hπ hg h,Matrix.one_apply_ne h.ne',sub_zero]
  rw [diagonal_U hπ hg,Matrix.one_apply_eq,sub_self]

theorem normalizer_upper (g : group π)
    (hg : g ∈ Subgroup.normalizer (U hπ : Set (group π))) : g.val.val.IsUpperTriangular := by
  let a := Flag.generator π
  have ha : a ∈ U hπ := shift_mem_U hπ _ _ _
  have hb : g * a * g⁻¹ ∈ U hπ := (Subgroup.mem_normalizer_iff.mp hg _).mp ha
  apply (Flag.alpha_regular π).intertwine (strict_of_mem_U hπ _ hb)
  rw [mul_sub,sub_mul,mul_one,one_mul,← Flag.generator_val]
  change (g * a).val.val - g.val.val = (g * a * g⁻¹ * g).val.val - g.val.val
  rw [inv_mul_cancel_right]

variable [Finite F]

theorem normalizer_U : Subgroup.normalizer (U hπ : Set (group π)) = U hπ ⊔ H π := by
  refine le_antisymm (fun g hg => Flag.upper_mem hπ g (normalizer_upper hπ g hg)) ?_
  exact sup_le (U hπ).le_normalizer (normalizes_H hπ)

include hπ in
theorem centralizer_H_le (hq : 27 ≤ Nat.card F) : Subgroup.centralizer (H π : Set (group π)) ≤ H π := by
  intro g hg
  have hd := centralizer_diagonal hπ hq hg
  have hu : g.val.val.IsUpperTriangular := fun _ _ h => hd _ _ (ne_of_gt h)
  obtain ⟨t,ht,he⟩ := Flag.normalize g hu
  have ho : diagonal π t * g = 1 := by
    apply Flag.one_of_first hπ _ ht
    intro j _
    by_cases hj : (0 : Fin 7) = j
    · rw [← hj,he,Matrix.one_apply_eq]
    change (D π t * g.val.val) 0 j = _
    rw [D,Matrix.diagonal_mul,hd 0 j hj,mul_zero,Matrix.one_apply_ne hj]
  rw [← inv_eq_of_mul_eq_one_right ho]
  exact (H π).inv_mem (diagonal_mem_H _ _)

end GI.Ree
