module

public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-!
# Integer estimates for choosing a batch

The rising factorial gives a simple substitute for the usual estimate
with Euler's constant. All inequalities also cover an empty domain.
-/

namespace GI.Position.Batches.Mixed

theorem choose_le {D b t : ℕ} (h : D ≤ b*t) : D.choose b ≤ (4*t)^b := by
  have h₁ : b^b ≤ b.factorial * 4^b := by
    refine (Nat.pow_succ_le_ascFactorial b b).trans ?_
    rw [Nat.ascFactorial_eq_factorial_mul_choose']
    apply Nat.mul_le_mul_left
    refine (Nat.choose_le_two_pow _ _).trans ?_
    rw [show (4 : ℕ) = 2^2 by rfl, ← Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  apply Nat.le_of_mul_le_mul_left _ b.factorial_pos
  rw [← Nat.descFactorial_eq_factorial_mul_choose]
  refine (Nat.descFactorial_le_pow _ _).trans ((Nat.pow_le_pow_left h b).trans ?_)
  rw [Nat.mul_pow,Nat.mul_pow,← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ h₁

theorem choose_min_le {D b t : ℕ} (ht : 0 < t) (h : D ≤ b*t) :
    D.choose (min D b) ≤ (4*t)^b := by
  rcases le_total b D with h'|h'
  · rw [min_eq_right h']
    exact choose_le h
  · rw [min_eq_left h',Nat.choose_self]
    exact Nat.pow_pos (Nat.mul_pos (by decide) ht)

def roundUp (s t : ℕ) := (s+t-1)/t

theorem roundUp_bounds (s : ℕ) {t : ℕ} (ht : 0 < t) :
    s ≤ roundUp s t*t ∧ roundUp s t*t ≤ s+t := by
  unfold roundUp
  have h := Nat.mod_add_div (s+t-1) t
  have m := Nat.mod_lt (s+t-1) ht
  rw [Nat.mul_comm t] at h
  omega

end GI.Position.Batches.Mixed
