module

public import GITheory.Group.Suzuki.Action.Diagonal
public import Mathlib.GroupTheory.Sylow

@[expose] public section

/-!
# The two triangular subgroups of the Suzuki group

Translations form a group of exponent dividing four. Together with
the diagonal matrices they form a subgroup normalizing translations.
-/

namespace GI.Suzuki

open Subgroup
variable {F : Type*} [Field F] {π : F ≃+* F} (hπ : ∀ x, π (π x) = x^2)

def U : Subgroup (group π) where
  carrier := {g | ∃ a b, shift π a b = g}
  one_mem' := ⟨0,0,shift_zero π⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,rfl⟩ ⟨c,d,rfl⟩
    exact ⟨_,_,(shift_mul hπ a b c d).symm⟩
  inv_mem' := by
    rintro _ ⟨a,b,rfl⟩
    exact ⟨_,_,(shift_inv hπ a b).symm⟩

def B : Subgroup (group π) where
  carrier := {g | ∃ a b c, shift π a b * diagonal π c = g}
  one_mem' := ⟨0,0,1,by rw [shift_zero,diagonal_one,one_mul]⟩
  mul_mem' := by
    rintro _ _ ⟨a,b,c,rfl⟩ ⟨d,e,f,rfl⟩
    rw [← mul_assoc,mul_assoc (shift π a b),diagonal_shift hπ,
      ← mul_assoc,shift_mul hπ,mul_assoc,diagonal_mul]
    exact ⟨_,_,_,rfl⟩
  inv_mem' := by
    rintro _ ⟨a,b,c,rfl⟩
    rw [mul_inv_rev,diagonal_inv,shift_inv hπ,diagonal_shift hπ]
    exact ⟨_,_,_,rfl⟩

theorem shift_mem_U (a b : F) : shift π a b ∈ U hπ := ⟨a,b,rfl⟩

theorem U_le_B : U hπ ≤ B hπ := by
  rintro _ ⟨a,b,rfl⟩
  exact ⟨a,b,1,by rw [diagonal_one,mul_one]⟩

theorem shift_mem_B (a b : F) : shift π a b ∈ B hπ :=
  U_le_B hπ (shift_mem_U hπ a b)

theorem diagonal_mem_B (c : Fˣ) : diagonal π c ∈ B hπ :=
  ⟨0,0,c,by rw [shift_zero,one_mul]⟩

theorem U_isPGroup : IsPGroup 2 (U hπ) := by
  rintro ⟨_,a,b,rfl⟩
  refine ⟨2,Subtype.ext ?_⟩
  exact shift_four hπ a b

theorem diagonal_mem_normalizer (c : Fˣ) : diagonal π c ∈ normalizer (U hπ) := by
  have move (d : Fˣ) {g : group π} (hg : g ∈ U hπ) :
      diagonal π d * g * (diagonal π d)⁻¹ ∈ U hπ := by
    obtain ⟨a,b,rfl⟩ := hg
    rw [diagonal_shift hπ,mul_inv_cancel_right]
    exact shift_mem_U hπ _ _
  rw [mem_normalizer_iff]
  intro g
  refine ⟨move c,fun h => ?_⟩
  have he := move c⁻¹ h
  rwa [← diagonal_inv,inv_inv,← mul_assoc,inv_mul_cancel_left,inv_mul_cancel_right] at he

theorem B_le_normalizer : B hπ ≤ normalizer (U hπ) := by
  rintro _ ⟨a,b,c,rfl⟩
  exact mul_mem ((U hπ).le_normalizer (shift_mem_U hπ a b)) (diagonal_mem_normalizer hπ c)

end GI.Suzuki
