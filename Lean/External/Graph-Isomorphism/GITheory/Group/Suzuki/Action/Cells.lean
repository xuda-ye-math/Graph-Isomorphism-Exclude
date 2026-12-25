module

public import GITheory.Group.Suzuki.Action.Opposite
public import GITheory.Group.Suzuki.Action.Bruhat
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

/-!
# The two Suzuki cells and the translation normalizer

The matrix factorization for reversed translations yields a
decomposition of the generated group. It also determines the
normalizer without counting the group.
-/

namespace GI.Suzuki

open Subgroup
variable {F : Type*} [Field F] {π : F ≃+* F} (hπ : ∀ x, π (π x) = x^2)

theorem diagonal_weyl (c : Fˣ) : diagonal π c * weyl π = weyl π * diagonal π c⁻¹ := by
  rw [weyl_diagonal,inv_inv]

def Cell (g : group π) : Prop :=
  g ∈ B hπ ∨ ∃ a b k, k ∈ B hπ ∧ g = shift π a b * weyl π * k

theorem cell_shift (a b : F) {g : group π} (h : Cell hπ g) : Cell hπ (shift π a b * g) := by
  rcases h with h | ⟨x,y,k,hk,rfl⟩
  · exact Or.inl (mul_mem (shift_mem_B hπ a b) h)
  rw [← mul_assoc,← mul_assoc,shift_mul hπ]
  exact Or.inr ⟨_,_,k,hk,rfl⟩

theorem cell_diagonal (c : Fˣ) {g : group π} (h : Cell hπ g) :
    Cell hπ (diagonal π c * g) := by
  rcases h with h | ⟨x,y,k,hk,rfl⟩
  · exact Or.inl (mul_mem (diagonal_mem_B hπ c) h)
  rw [← mul_assoc,← mul_assoc,diagonal_shift hπ,mul_assoc _ (diagonal π c),
    diagonal_weyl,← mul_assoc,mul_assoc _ (diagonal π c⁻¹)]
  exact Or.inr ⟨_,_,_,mul_mem (diagonal_mem_B hπ _) hk,rfl⟩

theorem cell_weyl {g : group π} (h : Cell hπ g) : Cell hπ (weyl π * g) := by
  rcases h with h | ⟨x,y,k,hk,rfl⟩
  · exact Or.inr ⟨0,0,g,h,by rw [shift_zero,one_mul]⟩
  rw [← mul_assoc,← mul_assoc]
  by_cases hz : x = 0 ∧ y = 0
  · obtain ⟨rfl,rfl⟩ := hz
    rw [shift_zero,mul_one,weyl_mul,one_mul]
    exact Or.inl hk
  obtain ⟨a,b,r,s,c,he⟩ := bruhat hπ x y hz
  have hw : weyl π * shift π x y * weyl π =
      shift π a b * diagonal π c * weyl π * shift π r s := Subtype.ext (Units.ext he)
  rw [hw,mul_assoc _ (diagonal π c),diagonal_weyl,← mul_assoc,
    mul_assoc _ (shift π r s),mul_assoc _ (diagonal π c⁻¹)]
  exact Or.inr ⟨a,b,_,mul_mem (diagonal_mem_B hπ _) (mul_mem (shift_mem_B hπ r s) hk),rfl⟩

theorem cells (g : group π) : Cell hπ g := by
  refine Subgroup.closure_induction_left
    (p := fun g hg => Cell hπ ⟨g,hg⟩) (Or.inl (one_mem _)) ?_ ?_ g.property
  · rintro _ (⟨a,b,rfl⟩|⟨c,rfl⟩|rfl) y hy ih
    · exact cell_shift hπ a b ih
    · exact cell_diagonal hπ c ih
    · exact cell_weyl hπ ih
  · rintro _ (⟨a,b,rfl⟩|⟨c,rfl⟩|rfl) y hy ih
    · change Cell hπ ((shift π a b)⁻¹ * ⟨y,hy⟩)
      rw [shift_inv hπ]
      exact cell_shift hπ _ _ ih
    · change Cell hπ ((diagonal π c)⁻¹ * ⟨y,hy⟩)
      rw [diagonal_inv]
      exact cell_diagonal hπ _ ih
    · change Cell hπ ((weyl π)⁻¹ * ⟨y,hy⟩)
      rw [weyl_inv]
      exact cell_weyl hπ ih

theorem normalizer_U : normalizer (U hπ) = B hπ := by
  refine le_antisymm ?_ (B_le_normalizer hπ)
  intro g hg
  rcases cells hπ g with h | ⟨a,b,k,hk,rfl⟩
  · exact h
  have hm := mul_mem hg (inv_mem (B_le_normalizer hπ hk))
  rw [mul_inv_cancel_right] at hm
  have he := mul_mem (inv_mem (B_le_normalizer hπ (shift_mem_B hπ a b))) hm
  rw [inv_mul_cancel_left] at he
  exact (weyl_not_normalizer hπ he).elim

end GI.Suzuki
