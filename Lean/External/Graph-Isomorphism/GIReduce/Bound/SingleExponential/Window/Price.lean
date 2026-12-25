module

public import GITheory.Bound.SingleExponential.Scale
public import GIReduce.Bound.Enumeration.Window.Price

@[expose] public section

/-!
# The existing full-window computation at the smaller price

The auxiliary change of degree preserves the exact task and all
charges. Its work factor is bounded using the binary logarithm.
-/

namespace GI.SingleExponential.Window

open GI.Faithful GI.Faithful.Window
export GI.Enumeration.Window (solve solve_correct paid stringPower string_priced directExponent
  shortExponent atDegree atDegree_task atDegree_price short_domain)

variable {a b d N : ℕ} (e : ℕ) (x : Faithful.Input d)

theorem direct_priced (hd : 5 ≤ d) (hn : x.degree ≤ requestScale d ^ a) :
    (solve e x).2 ≤ workScale d ^ directExponent a e := by
  have hs : x.degree ≤ ceiling d a := hn.trans
    (Nat.pow_le_pow_right (request_pos d) (Nat.le_succ _))
  exact priced Bridge.algorithm e x string_priced hd hs

theorem inflated_le (hN : 16 ≤ N) :
    (Inflated.scale d N).W ≤ (workScale d * N) ^ 2 := by
  change 2 ^ (d + Nat.clog 2 N) ≤ _
  rw [Nat.pow_add, Nat.mul_pow]
  apply Nat.mul_le_mul (Nat.le_self_pow (by decide) _)
  rw [Nat.pow_two]
  exact (Binary.pow_clog_le (by omega : 1 < N)).trans (Nat.mul_le_mul_right _ (by omega))

theorem small_priced (hd : 5 ≤ d) (hN : 16 ≤ N)
    (hn : x.degree ≤ requestScale d ^ a * (Nat.clog 2 N + 1) ^ b) :
    (solve e x).2 ≤ workScale d ^ shortExponent a b e * N ^ shortExponent a b e := by
  rw [← atDegree_price e x N, ← Nat.mul_pow, shortExponent, Nat.mul_comm _ 2, Nat.pow_mul]
  exact (priced Bridge.algorithm e (atDegree x N) string_priced
    (Inflated.large hd N) (short_domain x hn)).trans (Nat.pow_le_pow_left (inflated_le hN) _)

end GI.SingleExponential.Window
