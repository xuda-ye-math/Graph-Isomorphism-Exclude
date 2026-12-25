module

public import GITheory.FPT.Sporadic

@[expose] public section

/-!
# Absolute constants for the fixed classification catalog

The graph algorithm never takes a presentation or a table of orders as input.
The finite maximum enters the proof through one natural number fixed before
choosing the algorithm. Binary powers let the price routines use fixed exponents.
-/

noncomputable section

namespace GI.CFSG

namespace Scale

/-- The extra binary exponent used to choose a common power of two. -/
def shift : ℕ := Nat.clog 2 (Nat.clog 2 sporadicOrder + 1)

/-- A power of two strictly above the binary lengths needed for sporadic orders. -/
def factor : ℕ := 2 ^ shift

theorem factor_pos : 0 < factor := Nat.pow_pos (by decide : 0 < 2)

theorem bits_lt : Nat.clog 2 sporadicOrder < factor :=
  Nat.le_pow_clog (by decide : 1 < 2) _

theorem order_le : sporadicOrder ≤ 2 ^ factor :=
  (Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) bits_lt.le)

/-- Lower threshold for a direct height payment. -/
def floor : ℕ := 2 ^ (64 + 2 * shift)

theorem floor_eq : floor = 2^64 * factor^2 := by
  rw [floor, factor, pow_add, ← pow_mul, Nat.mul_comm shift]

theorem floor_ge : 2^64 ≤ floor := Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)

/-- A fixed exponent for the order of outer automorphism groups in the degree
of any faithful permutation representation. -/
def outerPower : ℕ := max (2^34) (12 * factor)

theorem outerPower_pos : 0 < outerPower :=
  (by decide : 0 < (2^34 : ℕ)).trans_le (le_max_left _ _)

theorem outerPower_le : outerPower ≤ 2^34 * factor :=
  max_le (Nat.le_mul_of_pos_right _ factor_pos) (Nat.mul_le_mul_right _ (by decide))

end Scale

variable {T : Type} [Group T]

theorem Sporadic.binary_order (h : Sporadic T) : Nat.card T ≤ 2 ^ Scale.factor :=
  h.order.trans Scale.order_le

theorem Sporadic.aut_order [Finite T] (h : Sporadic T) :
    Nat.card (MulAut T) ≤ 2 ^ (12 * Scale.factor) := by
  rw [Nat.mul_comm 12, Nat.pow_mul]
  exact h.aut_power.trans (Nat.pow_le_pow_left h.binary_order _)

end GI.CFSG

