module

public import GIReduce.Bound.Quartic.Inflation.Domain
public import GIReduce.Bound.Quartic.Cyclic.Ordinary

@[expose] public section

/-!
# Packet capacity at a fixed fourth-power parameter

Every packet in the normal traversal fits a fixed power of one
capacity. Its input exponent depends only on the promised index
exponent. Neither the domain size nor the running degree is used
as a polynomial exponent.
-/

namespace GI.Quartic.Inflation

open GI.Faithful GI.Faithful.Layer GI.Tables GI.Simple

variable {d k N b : ℕ} {t : TopQuestion d} {B U : Slice t.J}

def base (d N : ℕ) := workScale d * N^26

def capacity (d k N : ℕ) := base d N ^ (k+5)

theorem base_le (d k N : ℕ) : base d N ≤ capacity d k N :=
  Nat.le_self_pow (by omega) _

theorem ordinary_le (hd : 5 ≤ d) (k N : ℕ) : allowance d N ≤ capacity d k N :=
  (Nat.mul_le_mul_right _ (old_work_le hd)).trans (base_le _ _ _)

theorem parameter_le (k : ℕ) (hN : 16 ≤ N) : workScale d ≤ capacity d k N :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos (show 0 < N by omega))).trans (base_le _ _ _)

theorem size_le (d k N : ℕ) : N ≤ capacity d k N :=
  (Nat.le_self_pow (by decide : 26 ≠ 0) N).trans
    ((Nat.le_mul_of_pos_left _ (work_pos d)).trans (base_le _ _ _))

theorem enough (k : ℕ) (hN : 16 ≤ N) : 16 ≤ capacity d k N :=
  hN.trans (size_le _ _ _)

theorem log_le (d : ℕ) (hN : 16 ≤ N) :
    requestScale d * (Nat.clog 2 N + 1) ≤ base d N := by
  have hh : N ≤ 2 ^ (N - 1) := le_trans (by omega) (Binary.succ_le_pow _)
  have := Nat.clog_le_of_le_pow hh
  exact Nat.mul_le_mul (request_le_work d)
    ((by omega : Nat.clog 2 N + 1 ≤ N).trans (Nat.le_self_pow (by decide) _))

theorem request_bound (hd : 5 ≤ d) (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (w : PerfectStep B U) (z : GeneratorCoset (t.Source × t.Source)) :
    (request t w z).degree + 2 ≤ capacity d k N := by
  have hN := t.min_measure.trans h.1
  have ht := log_le d hN
  have h₂ := (two_le_request hd).trans
    ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans ht)
  have hm := (request_degree hd h he w z).trans (Nat.pow_le_pow_left ht _)
  exact Size.up h₂ (Size.plus h₂ hm (Size.one h₂)) (by omega)

def directExponent (k e : ℕ) :=
  luksExponent ((k+4)*2) ((k+4)*2) * Window.costPower e + 2 * Window.costPower e

theorem charge_bound (hd : 5 ≤ d) (h : SmallIndex k N t) (he : t.J.cyclicLifts = [])
    (w : PerfectStep B U) (z : GeneratorCoset (t.Source × t.Source)) (e : ℕ) :
    (Window.solve e (request t w z)).2 ≤ (capacity d k N)^directExponent k e :=
  (window_price hd h he w z e).trans (Size.mul
    (Nat.pow_le_pow_left (parameter_le _ (t.min_measure.trans h.1)) _)
    (Nat.pow_le_pow_left (size_le _ _ _) _))

end GI.Quartic.Inflation
