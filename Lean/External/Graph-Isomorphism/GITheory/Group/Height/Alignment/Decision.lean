module

public import GITheory.Group.Height.Alignment.Budget

@[expose] public section

/-!
# Exact test for the distinguished potential threshold

The ordinary potential is a binary logarithm of a positive integer.
Use one for a zero mass to include the padding convention for trivial
groups. The test itself takes only integer heights and masses.
-/

namespace GI.Height.Alignment

def weight (j m : ℕ) : ℕ := 2^j * max 1 m

def passes (j m k n : ℕ) : Bool := decide (8192 * weight j m ≤ 8193 * weight k n)

theorem weight_pos (j m : ℕ) : 0 < weight j m :=
  Nat.mul_pos (by positivity) (Nat.zero_lt_one.trans_le (le_max_left _ _))

theorem weight_bits (j m : ℕ) : weight j m < 2^(j + (Nat.log 2 m + 1)) := by
  rw [weight,pow_add]
  apply Nat.mul_lt_mul_of_pos_left _ (by positivity)
  exact max_lt (one_lt_pow₀ (by decide : 1 < (2 : ℕ)) (by omega))
    (Nat.lt_pow_succ_log_self (by decide) _)

variable {G H : Type} [Group G] [Finite G] [Group H] [Finite H]

theorem log_weight (G : Type) [Group G] [Finite G] :
    Real.logb 2 (weight (height G) (mass G)) = potential G := by
  have h : (0 : ℝ) < ↑(max 1 (mass G)) := by
    exact_mod_cast Nat.zero_lt_one.trans_le (le_max_left 1 (mass G))
  rw [weight,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,Real.logb_mul (by positivity) h.ne',
    Real.logb_pow,Real.logb_self_eq_one (by norm_num),mul_one,potential]
  by_cases hm : mass G = 0
  · simp [hm]
  rw [max_eq_right (Nat.one_le_iff_ne_zero.mpr hm)]

theorem passes_iff :
    passes (height G) (mass G) (height H) (mass H) = true ↔
      potential G ≤ potential H + Real.logb 2 (1 + 1/2^13) := by
  rw [passes,decide_eq_true_eq,← log_weight G,← log_weight H]
  let x := weight (height G) (mass G)
  let y := weight (height H) (mass H)
  have hx : (0 : ℝ) < x := by exact_mod_cast weight_pos _ _
  have hy : (0 : ℝ) < y := by exact_mod_cast weight_pos _ _
  have he : 8192 * x ≤ 8193 * y ↔ (x : ℝ) ≤ y * (1 + 1/2^13) := by
    rw [← Nat.cast_le (α := ℝ),Nat.cast_mul,Nat.cast_mul]
    norm_num
    constructor <;> intro h <;> linarith
  change 8192 * x ≤ 8193 * y ↔ Real.logb 2 x ≤ Real.logb 2 y + Real.logb 2 (1 + 1/2^13)
  rw [he,← Real.logb_mul hy.ne' (by norm_num)]
  constructor
  · exact Real.logb_le_logb_of_le (by norm_num) hx
  exact fun h => le_of_not_gt fun hn =>
    h.not_gt (Real.logb_lt_logb (by norm_num) (by positivity) hn)

end GI.Height.Alignment
