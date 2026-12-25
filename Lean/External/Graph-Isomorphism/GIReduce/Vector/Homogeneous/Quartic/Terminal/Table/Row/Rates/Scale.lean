module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Table.Block

@[expose] public section

/-!
# Rounding the terminal request scale

The degree-dependent table interface uses the original logarithmic
request scale. Rounding the binary exponent up in these units costs
at most a factor of two in the exponent. For local work the original
work scale raised to the degree lies between the two quartic budgets.
-/

namespace GI.Vector.Homogeneous.Terminal.Row

open GI.Faithful GI.Tables GI.Bound GI.Quartic

namespace Conversion

def units (d : ℕ) := d ^ 2 / (Scales.mk d).r ^ 2 + 1

theorem lower (d : ℕ) :
    requestScale d ≤ (Scales.mk d).P ^ units d := by
  rw [requestScale,Scales.P,← pow_mul,units,Nat.mul_add,Nat.mul_one]
  apply Nat.pow_le_pow_right (by decide)
  have hu : 0 < (Scales.mk d).r ^ 2 := Nat.pow_pos (Scales.mk d).r_pos
  have := Nat.div_add_mod (d ^ 2) ((Scales.mk d).r ^ 2)
  have := Nat.mod_lt (d ^ 2) hu
  omega

theorem upper {d : ℕ} (hd : 5 ≤ d) :
    (Scales.mk d).P ^ units d ≤ requestScale d ^ 2 := by
  rw [Scales.P,requestScale,← pow_mul,← pow_mul,units,Nat.mul_add,Nat.mul_one]
  apply Nat.pow_le_pow_right (by decide)
  have hr : (Scales.mk d).r ^ 2 ≤ d ^ 2 :=
    Nat.pow_le_pow_left (Nat.clog_le_of_le_pow (degree_pow hd)) _
  exact (Nat.add_le_add (Nat.mul_div_le _ _) hr).trans (Nat.mul_two _).symm.le

theorem lower_work (d : ℕ) :
    requestScale d ≤ (Scales.mk d).F ^ d := by
  rw [requestScale,Scales.F,← pow_mul,Nat.pow_two]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _
    (Nat.le_mul_of_pos_right _ (loglogUp_pos d)))

theorem upper_work {d : ℕ} (hd : 5 ≤ d) :
    (Scales.mk d).F ^ d ≤ workScale d := by
  have h : loglogUp d ≤ d ^ 2 := by
    have := Nat.log_le_self 2 (d + 4)
    have := Nat.log_le_self 2 (1 + Nat.log 2 (d + 4))
    have := Nat.mul_le_mul_right d hd
    rw [loglogUp,Nat.pow_two]
    omega
  rw [Scales.F,workScale,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  change d * loglogUp d * d ≤ d ^ 4
  exact (Nat.mul_le_mul_right d (Nat.mul_le_mul_left d h)).trans
    (show d * d ^ 2 * d ≤ d ^ 4 by rw [← Nat.pow_succ',← Nat.pow_succ])

end Conversion

end GI.Vector.Homogeneous.Terminal.Row
