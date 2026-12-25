module

public import GITheory.Group.Height.Alignment.Budget

@[expose] public section

/-!
# Size of a distinguished orbit

The comparison with the original parent pays for all of its positions.
It also applies at the target of a main link, where the full degree may
be different. The signs and the position permutations cost at most 257
per position in the integral mass convention.
-/

namespace GI.Height.Alignment

open GI.Height.Alternating

variable {G M : Type} [Group G] [Finite G] [Group M] [Finite M]

theorem ratio_of_potential (hm : 0 < mass M) (hh : height M ≤ height G)
    (hp : potential G ≤ potential M + Real.logb 2 (1 + 1/2^13)) :
    8192 * mass G ≤ 8193 * mass M := by
  have hpos : (0 : ℝ) < mass M := by exact_mod_cast hm
  have he : (mass G : ℝ) ≤ (1 + 1/2^13) * mass M := by
    by_contra! hn
    have hl := Real.logb_lt_logb (show (1 : ℝ) < 2 by norm_num) (by positivity) hn
    rw [Real.logb_mul (by norm_num) hpos.ne'] at hl
    have ht : (height M : ℝ) ≤ height G := by exact_mod_cast hh
    unfold potential at hp
    linarith
  exact_mod_cast (show (8192 : ℝ) * mass G ≤ 8193 * mass M by linarith)

variable {o d s t : ℕ}

/-- All quantities on the two sides are integers, so this test does
not require approximating logarithms. -/
structure Fraction (o d t s : ℕ) : Prop where
  positive : 0 < d
  positions : d ≤ o
  support : s ≤ t
  ratio : 8192 * (o * massAt t) ≤ 8193 * (d * (massAt s + 257))

namespace Fraction

variable (h : Fraction o d t s) (ht : 5 ≤ t) (hII : ¬ Alternating.TypeI t)

include h ht hII

theorem near : 2^10*t < 2^10*s + t := by
  have h₁ := h.ratio
  have h₂ : d * massAt t ≤ o * massAt t := Nat.mul_le_mul_right _ h.positions
  have h₃ : 8192 * massAt t ≤ 8193 * (massAt s + 257) := by
    apply Nat.le_of_mul_le_mul_left _ h.positive
    rw [mul_left_comm,mul_left_comm d 8193]
    omega
  rw [saturated_near ht hII (show t ≤ 2*t by omega)] at h₃
  have h₄ : massAt s ≤ altCost s := min_le_right _ _
  have := Alternating.large ht hII
  unfold altCost at h₃ h₄
  omega

omit h in
private theorem large : 2^30 * 257 ≤ massAt t := by
  rw [saturated_near ht hII (show t ≤ 2*t by omega)]
  have := Alternating.large ht hII
  unfold altCost
  omega

theorem majority : 2047 * o < 2048 * d := by
  by_contra! hn
  have h₁ := h.ratio
  have h₂ := Nat.mul_le_mul_right (massAt t) hn
  have h₃ := Nat.mul_le_mul_left d (mass_mono h.support)
  have h₄ := Nat.mul_le_mul_left d (large ht hII)
  have := h.positive
  rw [mul_add] at h₁
  rw [mul_assoc,mul_assoc] at h₂
  omega

theorem outside : (o-d) * (massAt t + 257) < d * massAt s := by
  have h₁ := h.ratio
  have hb := h.majority ht hII
  have hm := Nat.mul_le_mul_right (massAt t) (show o-d ≤ d by omega)
  have h₂ := Nat.mul_le_mul_left o (large ht hII)
  have h₃ := Nat.mul_le_mul_left d (large ht hII)
  have := h.positive
  have := h.positions
  have h₄ : (o-d)*massAt t + d*massAt t = o*massAt t := by
    rw [← add_mul,Nat.sub_add_cancel h.positions]
  rw [mul_add] at h₁ ⊢
  omega

omit h in
private theorem half {a : ℕ} (ha : 2^10*t < 2^10*a + t) :
    2 * (256 * (t-a) + 257) ≤ massAt t := by
  rw [saturated_near ht hII (show t ≤ 2*t by omega)]
  have := Alternating.large ht hII
  unfold altCost
  omega

theorem complement {a : ℕ} (ha : 2^10*t < 2^10*a + t) :
    o * (256 * (t-a) + 257) < d * massAt s := by
  have h₁ := h.ratio
  have h₂ := Nat.mul_le_mul_left o (large ht hII)
  have h₄ := Nat.mul_le_mul_left o (half ht hII ha)
  rw [mul_left_comm] at h₄
  rw [mul_add] at h₁
  have := h.positive
  have := h.positions
  omega

end Fraction
end GI.Height.Alignment
