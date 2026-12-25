module

public import GITheory.Group.Suzuki.Action.BruhatNorm

@[expose] public section

/-!
# The two translation parameters in the Suzuki big cell

Both outer translations have the inverse of the original norm.
The diagonal matrix is parametrized by the twist of the norm
divided by the norm itself.
-/

namespace GI.Suzuki.Bruhat

variable {F : Type*} [Field F] {π : F ≃+* F} {a b : F}
    (hπ : ∀ x, π (π x) = x^2) (hn : N π a b ≠ 0)

include hπ hn

theorem leftM : M π (b / N π a b) (a / N π a b) = M π a b / π (N π a b) := by
  let _ : CharP F 2 := charP hπ
  have ht := (map_ne_zero_iff π π.injective).mpr hn
  rw [M,map_div₀]
  field_simp
  rw [twistN hπ,N,M]
  ring_nf
  reduce_mod_char!

theorem leftN : N π (b / N π a b) (a / N π a b) = (N π a b)⁻¹ := by
  have ht := (map_ne_zero_iff π π.injective).mpr hn
  rw [norm_eq,leftM hπ hn,map_div₀]
  field_simp
  linear_combination -(twist_eq hπ a b)

theorem rightM : M π (M π a b / N π a b) (b / π (N π a b)) = a / N π a b := by
  let _ : CharP F 2 := charP hπ
  have ht := (map_ne_zero_iff π π.injective).mpr hn
  rw [M,map_div₀]
  field_simp
  rw [twistN hπ,twistM hπ,N,M]
  ring_nf
  reduce_mod_char!

theorem rightN : N π (M π a b / N π a b) (b / π (N π a b)) = (N π a b)⁻¹ := by
  rw [norm_eq,rightM hπ hn,map_div₀,hπ]
  field_simp
  linear_combination -(norm_eq π a b)

theorem torus_value : π (N π a b) / N π a b * π (π (N π a b) / N π a b) = N π a b := by
  have ht := (map_ne_zero_iff π π.injective).mpr hn
  rw [map_div₀,hπ]
  field_simp

end GI.Suzuki.Bruhat
