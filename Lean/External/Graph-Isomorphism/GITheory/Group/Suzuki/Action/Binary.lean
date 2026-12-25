module

public import GITheory.Group.Suzuki.Root

@[expose] public section

/-!
# The twisting relation forces characteristic two

Additivity of the square map at one suffices. This recovers the
characteristic directly from the stated Suzuki family hypothesis.
-/

namespace GI.Suzuki

variable {F : Type*} [Field F] {π : F ≃+* F}

theorem char_two (hπ : ∀ x, π (π x) = x^2) : (2 : F) = 0 := by
  have h := hπ (1+1)
  rw [map_add,map_one,map_add,map_one] at h
  linear_combination -h

theorem charP (hπ : ∀ x, π (π x) = x^2) : CharP F 2 := by
  apply (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr
  simpa using char_two hπ

end GI.Suzuki
