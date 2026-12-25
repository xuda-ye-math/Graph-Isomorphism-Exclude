module

public import GIModel.Cost
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Parameters for the first permutation phase

The threshold is fixed at the initial degree. It never changes when a
restriction removes letters. Both logarithms are binary.
-/

namespace GI.Auxiliary.Normalization

def threshold (s : ℕ) := max 8 (Nat.clog 2 (s+2))

def width (s : ℕ) := (s+threshold s-1)/threshold s

def bits (s : ℕ) := 3 * loglogUp s

theorem eight (s : ℕ) : 8 ≤ threshold s := le_max_left _ _

theorem threshold_pos (s : ℕ) : 0 < threshold s := lt_of_lt_of_le (by decide) (eight s)

theorem big (s : ℕ) : s + 2 ≤ 2^threshold s :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (le_max_right _ _))

theorem threshold_le (s : ℕ) : threshold s ≤ 2^bits s := by
  have hh : 1 ≤ loglogUp s := Nat.le_add_right _ _
  have ha : (8 : ℕ) ≤ 2^bits s := by
    change 2^3 ≤ 2^bits s
    exact Nat.pow_le_pow_right (by decide) (by unfold bits; omega)
  have hb : Nat.clog 2 (s+2) ≤ 1 + Nat.log 2 (s+4) := by
    rw [Nat.clog_le_iff_le_pow (by decide),Nat.add_comm 1]
    exact (show s+2 ≤ s+4 by omega).trans ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le)
  have hc : 1 + Nat.log 2 (s+4) ≤ 2^loglogUp s := by
    unfold loglogUp
    rw [Nat.add_comm 1 (Nat.log 2 (1 + Nat.log 2 (s+4)))]
    exact (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le
  exact max_le ha (hb.trans (hc.trans
    (Nat.pow_le_pow_right (by decide) (by unfold bits; omega))))

theorem cover (s : ℕ) : s ≤ threshold s * width s := by
  have h := Nat.div_add_mod (s+threshold s-1) (threshold s)
  have hp := threshold_pos s
  have hm := Nat.mod_lt (s+threshold s-1) hp
  unfold width
  omega

theorem factorial_bound {v h : ℕ} (hv : v ≤ 2^h) : v.factorial ≤ 2^(h*v) := by
  rw [pow_mul]
  exact (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hv _)

theorem small_bound {v s : ℕ} (hv : v < threshold s) :
    v.factorial ≤ 2^(bits s*v) := factorial_bound (hv.le.trans (threshold_le _))

theorem block_bound {a s : ℕ} (ha : a ≤ s) : a.factorial ≤ 2^(threshold s*a) :=
  factorial_bound (ha.trans ((Nat.le_add_right _ 2).trans (big s)))

end GI.Auxiliary.Normalization
