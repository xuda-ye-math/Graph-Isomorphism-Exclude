module

public import GITheory.Group.Height.Proper.Size

@[expose] public section

/-!
# Mass and potential allowances for the alternating stage

The two support thresholds are measured with integer inequalities.
The larger permutation coefficient in the integral mass changes the
per-position allowance to 257, including one unit for the sign.
-/

namespace GI.Height.Alignment

open GI.Height.Alternating

variable {s t d : ℕ}

/-- The stricter threshold, including the upper bound on support size. -/
structure Near (t s : ℕ) : Prop where
  le : s ≤ t
  large : 2^20*t < 2^20*s + t

theorem Near.first (h : Near t s) (ht : 5 ≤ t) : 2^10*t < 2^10*s + t := by
  have := h.large
  omega

theorem Near.lower (h : Near t s) (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) :
    7 ≤ s := by
  have := h.large
  have := Alternating.large ht hII
  omega

theorem first_mass (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) (hs : 2^10*t < 2^10*s + t) :
    512 * (massAt t + 257) ≤ 513 * massAt s := by
  rw [saturated_near ht hII (show t ≤ 2*t by omega),
    saturated_near ht hII (show t ≤ 2*s by omega)]
  have := Alternating.large ht hII
  unfold altCost
  omega

theorem Near.mass (h : Near t s) (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) :
    524288 * (massAt t + 257) ≤ 524289 * massAt s := by
  have := h.large
  rw [saturated_near ht hII (show t ≤ 2*t by omega),
    saturated_near ht hII (show t ≤ 2*s by omega)]
  have := Alternating.large ht hII
  unfold altCost
  omega

theorem Near.remaining (h : Near t s) (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t) :
    massAt t + 257 = massAt s + (256*(t-s) + 257) := by
  have := h.large
  have := h.le
  rw [saturated_near ht hII (show t ≤ 2*t by omega),
    saturated_near ht hII (show t ≤ 2*s by omega)]
  have := Alternating.large ht hII
  unfold altCost
  omega

theorem Near.scale (h : Near t s) (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t)
    (d : ℕ) :
    524288 * (d * (massAt t + 257)) ≤ 524289 * (d * massAt s) := by
  rw [mul_left_comm,mul_left_comm 524289]
  exact Nat.mul_le_mul_left _ (h.mass ht hII)

variable {G H M : Type} [Group G] [Finite G] [Group H] [Finite H] [Group M] [Finite M]

/-- Even if every representative coordinate costs the full parent mass,
one representative for two positions leaves a uniform saving. -/
theorem linked (h : Near t s) (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t)
    (hn : Nontrivial G) (hh : height G ≤ height H)
    {m : ℕ} (hp : m ≤ d * (massAt t + 257)) (hm : m ≤ mass H)
    (hl : 2 * mass G + 2 * (d * massAt s) ≤ d * massAt t + 2*m) :
    potential G + 1/32 ≤ potential H := by
  have hs := h.scale ht hII d
  rw [mul_add] at hs hp
  have hb := potential.ratio hn hh (a := 3) (by decide) (by omega)
  norm_num at hb
  linarith

theorem log_allowance {a : ℝ} (ha : 0 < a) : Real.logb 2 (1 + 1/a) ≤ 2/a := by
  rw [Real.logb,div_le_div_iff₀ (Real.log_pos (by norm_num)) ha]
  have hl := Real.log_le_sub_one_of_pos (show 0 < 1 + 1/a by positivity)
  have ht := Real.one_sub_inv_le_log_of_pos (show (0 : ℝ) < 2 by norm_num)
  have hh := mul_le_mul_of_nonneg_right hl ha.le
  rw [add_sub_cancel_left,one_div_mul_cancel ha.ne'] at hh
  norm_num at ht
  linarith

theorem upper_ratio {a : ℕ} (ha : 0 < a) (hn : Nontrivial G) (hh : height G ≤ height M)
    (hm : a * mass G ≤ (a+1) * mass M) :
    potential G ≤ potential M + Real.logb 2 (1 + 1 / (a : ℝ)) := by
  have hp : (0 : ℝ) < a := by exact_mod_cast ha
  have hg : (0 : ℝ) < mass G := by exact_mod_cast mass.pos G
  have hm' : (a : ℝ) * mass G ≤ ((a : ℝ)+1) * mass M := by exact_mod_cast hm
  have he : (mass G : ℝ) ≤ (1 + 1 / (a : ℝ)) * mass M := by
    apply (mul_le_mul_iff_right₀ hp).mp
    rw [← mul_assoc,mul_add,mul_one,mul_one_div_cancel hp.ne']
    exact hm'
  have hmpos : (mass M : ℝ) ≠ 0 := by
    intro hz
    rw [hz,mul_zero] at he
    exact hg.not_ge he
  have hl := Real.logb_le_logb_of_le (show (1 : ℝ) < 2 by norm_num) hg he
  rw [Real.logb_mul (by positivity) hmpos] at hl
  have ht : (height G : ℝ) ≤ height M := by exact_mod_cast hh
  unfold potential
  linarith

/-- Losing the main projection's full allowance leaves half of it on the row. -/
theorem unselected {Φ : ℝ} (hn : Nontrivial G) (hh : height G ≤ height M)
    (hm : 512 * mass G ≤ 513 * mass M) (hp : potential M + 1/32 ≤ Φ) :
    potential G + 1/64 ≤ Φ := by
  have h := upper_ratio (a := 512) (by decide) hn hh hm
  have hl := log_allowance (show (0 : ℝ) < 512 by norm_num)
  norm_num at h
  linarith

/-- The stricter support threshold leaves the decrement used by the task rank. -/
theorem undistinguished {Φ : ℝ} (hn : Nontrivial G) (hh : height G ≤ height M)
    (hm : 524288 * mass G ≤ 524289 * mass M)
    (hp : potential M + Real.logb 2 (1 + 1/2^13) ≤ Φ) :
    potential G + 1/2^15 ≤ Φ := by
  have h := upper_ratio (a := 524288) (by decide) hn hh hm
  have hl := log_allowance (show (0 : ℝ) < 524288 by norm_num)
  have he := potential.log_saving (a := 8192) (by decide)
  norm_num at h hl he hp ⊢
  linarith

end GI.Height.Alignment
