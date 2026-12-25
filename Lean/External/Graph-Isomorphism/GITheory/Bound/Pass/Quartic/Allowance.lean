module

public import Mathlib.Data.Nat.Log

@[expose] public section

/-!
# A quartic allowance for the logarithmic order of a new action

A split introduces a permutation action on its blocks. The only other
use of this allowance is the index of a cyclic subgroup at a terminal
vector task. It bounds logarithms, so its polynomial degree does not
enter the degree exponent of the public running time.
-/

namespace GI.Bound.CurrentTop

def allowance (d b : ℕ) := 2 ^ 20 * (d + 2 + Nat.clog 2 b) ^ 4

variable {d b c e h t : ℕ}

theorem allowance_mono (hbc : b ≤ c) : allowance d b ≤ allowance d c :=
  Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_left (Nat.clog_mono_right _ hbc) _) _)

theorem allowance_factor (hh : h ≤ 2 ^ 20) (he : e ≤ (d + 2 + Nat.clog 2 b) ^ 2) :
    h * e * Nat.clog 2 b ≤ allowance d b := by
  have hc : Nat.clog 2 b ≤ (d + 2 + Nat.clog 2 b) ^ 2 :=
    (Nat.le_add_left _ _).trans (Nat.le_self_pow (by decide) _)
  refine (Nat.mul_le_mul (Nat.mul_le_mul hh he) hc).trans ?_
  rw [Nat.mul_assoc, ← Nat.pow_add]
  exact le_rfl

theorem allowance_estimate (hd : d + 2 ≤ t) (hc : Nat.clog 2 b ≤ c * t ^ 2) :
    allowance d b ≤ 2 ^ 20 * (c + 1) ^ 4 * t ^ 8 := by
  have hs : d + 2 + Nat.clog 2 b ≤ (c + 1) * t ^ 2 := by
    rw [Nat.succ_mul, Nat.add_comm (_ * _)]
    exact Nat.add_le_add (hd.trans (Nat.le_self_pow (by decide) _)) hc
  refine (Nat.mul_le_mul_left (2 ^ 20) (Nat.pow_le_pow_left hs 4)).trans ?_
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.mul_assoc]

end GI.Bound.CurrentTop
