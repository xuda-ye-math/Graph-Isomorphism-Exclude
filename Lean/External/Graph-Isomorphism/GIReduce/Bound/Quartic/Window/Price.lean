module

public import GIReduce.Bound.Quartic.Window.Charge
public import GIReduce.Bound.Quartic.Luks.Class
public import GITheory.Bound.Quartic.Local

@[expose] public section

/-!
# Quartic prices for the restored faithful intersection

The Luks input has the square of the original degree and at most twice
as many generators as points. Both exponents in the degree bound double.
The work of restriction, lifting and compression has a fixed polynomial
overhead independent of the group parameter.
-/

namespace GI.Quartic.Window

open GI.Faithful GI.Faithful.Window

variable {d a b N : ℕ} (e : ℕ) (x : Input d)

theorem direct_priced (hd : 5 ≤ d) (hn : x.degree ≤ requestScale d ^ a) :
    (solve e x).2 ≤ workScale d ^ (luksExponent (a * 2) 0 * costPower e) := by
  have hq : (task x).n ≤ requestScale d ^ (a * 2) := by
    rw [pow_mul, sq]
    exact Nat.mul_le_mul hn hn
  rw [pow_mul]
  exact charge e x (Luks.primBounded_of_gammaHat (task_class x)) (Nat.succ_pos _)
    (luks_direct hd hq (task_length x))

theorem small_priced (hd : 5 ≤ d) (hN : 16 ≤ N)
    (hn : x.degree ≤ requestScale d ^ a * (Nat.clog 2 N + 1) ^ b) :
    (solve e x).2 ≤ workScale d ^ (luksExponent (a * 2) (b * 2) * costPower e) *
      N ^ (2 * costPower e) := by
  have hq : (task x).n ≤ requestScale d ^ (a * 2) * (Nat.clog 2 N + 1) ^ (b * 2) := by
    rw [pow_mul, pow_mul, ← mul_pow, sq]
    exact Nat.mul_le_mul hn hn
  rw [pow_mul, pow_mul, ← mul_pow]
  exact charge e x (Luks.primBounded_of_gammaHat (task_class x)) (Nat.succ_pos _)
    (luks_cost hd hN hq (task_length x))

end GI.Quartic.Window
