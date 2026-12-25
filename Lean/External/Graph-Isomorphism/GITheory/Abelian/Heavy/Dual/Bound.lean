module

public import GITheory.Abelian.Heavy.Dual.Joint

@[expose] public section

/-!
# The centralizer of a large normal subgroup

Two reciprocal power inequalities imply the product bound on the
logarithms. Comparing powers directly gives every rational threshold
without any rounding, including the threshold at the order of V.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.Linear Subgroup

variable {F V : Type*} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)}

/-- Step 2 of the normalizer bound, expressed using exact integer powers. -/
theorem dual_powers (hi : Irreducible H.subtype) (N : Subgroup H) [N.Normal] :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.card N ^ r ≤ Nat.card V ^ s ∧
      Nat.card (centralizer (N : Set H)) ^ s ≤ Nat.card V ^ r :=
  Dual.commuting hi le_rfl

theorem dual_threshold (hi : Irreducible H.subtype) (N : Subgroup H) [N.Normal]
    {a b : ℕ} (hl : Nat.card V ^ b < Nat.card N ^ a) :
    Nat.card (centralizer (N : Set H)) ^ b < Nat.card V ^ a := by
  obtain ⟨r,s,hr,_,hN,hC⟩ := dual_powers hi N
  by_contra! h
  have h₁ := Nat.pow_lt_pow_left hl hr.ne'
  have h₂ := Nat.pow_le_pow_left hN a
  have h₃ := Nat.pow_le_pow_left h s
  have h₄ := Nat.pow_le_pow_left hC b
  rw [← pow_mul,← pow_mul] at h₁ h₂ h₃ h₄
  rw [mul_comm r a,mul_comm s a] at h₂
  rw [mul_comm s b,mul_comm r b] at h₄
  exact h₁.not_ge (h₂.trans (h₃.trans h₄))

theorem dual_strict (hi : Irreducible H.subtype) (N : Subgroup H) [N.Normal]
    (hl : Nat.card V < Nat.card N) :
    Nat.card (centralizer (N : Set H)) < Nat.card V := by
  simpa only [pow_one] using dual_threshold hi N (a := 1) (b := 1) (by simpa only [pow_one])

theorem dual (hi : Irreducible H.subtype) (N : Subgroup H) [N.Normal]
    (hl : Nat.card V < Nat.card N) :
    Nat.card (centralizer (N : Set H)) ≤ Nat.card V :=
  (dual_strict hi N hl).le

end GI.Abelian.Heavy.Normalizer
