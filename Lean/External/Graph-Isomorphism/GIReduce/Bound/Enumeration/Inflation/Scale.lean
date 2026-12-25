module

public import GIReduce.Bound.Inflation.Stage
public import GIReduce.Bound.Inflation.Packet
public import GIReduce.Bound.Enumeration.Inflation.Cyclic

@[expose] public section

/-!
# Packet capacity at the enumeration scale

Every packet in the normal traversal fits a fixed power of one
capacity. Its input exponent depends only on the promised index
exponent. Neither the domain size nor the running degree is used
as a polynomial exponent.
-/

namespace GI.Enumeration.Inflation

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

theorem affine_bound (hd : 5 ≤ d) : (projectedCap d N)^b ≤ (capacity d k N)^b :=
  Nat.pow_le_pow_left ((Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide : 26 ≠ 0) _)).trans
    (ordinary_le hd k N)) _

end GI.Enumeration.Inflation
