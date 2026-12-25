module

public import GITheory.Bound.Quartic.Scale

@[expose] public section

/-!
# Carrying prior local subroutine bounds into quartic work estimates

This comparison changes only the base of the local work monomial.
It leaves the number and size of the outgoing requests unchanged.
-/

namespace GI.Quartic

variable {d : ℕ}

theorem old_work_le (hd : 5 ≤ d) : (Scales.mk d).F ≤ workScale d := by
  have h : loglogUp d ≤ d^2 := by
    have := Nat.log_le_self 2 (d + 4)
    have := Nat.log_le_self 2 (1 + Nat.log 2 (d + 4))
    have := Nat.mul_le_mul_right d hd
    rw [loglogUp, Nat.pow_two]
    omega
  apply Nat.pow_le_pow_right (by decide)
  refine (Nat.mul_le_mul_left d h).trans ?_
  rw [← Nat.pow_succ']
  exact Nat.pow_le_pow_right (by omega) (by decide)

theorem old_eval_le (hd : 5 ≤ d) (m : Bound.Monomial) (n : ℕ) :
    m.eval (Scales.mk d).F n ≤ m.eval (workScale d) n :=
  m.monotone (old_work_le hd) le_rfl

end GI.Quartic
