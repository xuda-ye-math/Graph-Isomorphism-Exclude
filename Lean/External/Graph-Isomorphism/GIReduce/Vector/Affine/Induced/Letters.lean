module

public import GIReduce.Vector.Affine.Induced.Domain

@[expose] public section

/-!
# Position price with at most 8kd retained letters

A fixed multiple of d inside the iterated logarithm changes the
estimate by a fixed factor depending on k alone.
-/

namespace GI.Vector.Affine.Price

open GI.Tables GI.Faithful GI.Faithful.Inflated GI.Vector.Affine.Frame

variable {d a k m s n D : ℕ}

open GI.Primitive GI.Position.BudgetTest

def letterPower (k : ℕ) := Job.letterExponent * (8*k+1) * (8*k+3)

theorem height_mul (k n : ℕ) : height (k*n) ≤ k + height n := by
  apply height_of_lt (by have := height_pos n; omega)
  rw [pow_add]
  exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_two_pow_self) (height_bound n).le (by positivity)

theorem height_twice (d : ℕ) : height (height d) ≤ loglogUp d := by
  unfold height loglogUp
  rw [Nat.add_comm 1 (Nat.log _ _),Nat.add_comm 1 (Nat.log _ _)]
  exact Nat.add_le_add_right (Nat.log_mono_right
    (Nat.add_le_add_right (Nat.log_mono_right (Nat.le_add_right _ _)) _)) _

theorem doubled {x : ℕ} (hx : x ≤ k*d) :
    height (height x) ≤ (k+2) * loglogUp d := by
  have h := (height_mono hx).trans (height_mul _ _)
  have hp := height_pos d
  have h' : height x ≤ (k+1) * height d := by
    rw [Nat.succ_mul]
    exact h.trans (Nat.add_le_add_right (Nat.le_mul_of_pos_right _ hp) _)
  refine (height_mono h').trans ((height_mul _ _).trans ?_)
  rw [Nat.succ_mul]
  exact Nat.add_le_add (Nat.le_mul_of_pos_right _ (loglogUp_pos _)) (height_twice _)

theorem letters (hd : 1 ≤ d) :
    LetterCover.cap (8*k*d) ≤ (Scales.mk d).F ^ letterPower k := by
  have hx : max 1 (8*k*d) ≤ (8*k+1)*d := by rw [Nat.succ_mul (8*k) d]; omega
  rw [LetterCover.cap,Scales.F,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_left _ hx) (doubled hx)).trans ?_
  change Job.letterExponent * _ * _ ≤ _
  rw [letterPower]
  exact le_of_eq (by ring)

end GI.Vector.Affine.Price
