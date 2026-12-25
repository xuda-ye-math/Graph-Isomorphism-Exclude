module

public import GITheory.Group.Height.Coarse
public import GITheory.Group.Height.Gap

@[expose] public section

/-!
# Numeric margin for primitive groups

A capped price on a quadratic binary volume grows linearly in the
binary length. A smaller alternating degree uses the power gap instead.
-/

namespace GI.Height.Primitive

open GI.CFSG

variable {v s t n b e : ℕ}

theorem logarithm_gap (hv : 5 ≤ v) (h : v^4 ≤ 2^40*s^3) :
    4 * Nat.log 2 v ≤ 43 + 3 * Nat.log 2 s := by
  have h1 := Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (show v ≠ 0 by omega)) 4
  have h2 := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le 3
  have he := h1.trans (h.trans (Nat.mul_le_mul_left _ h2))
  rw [← pow_mul,← pow_mul,← pow_add,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at he
  omega

theorem r_bound (hs : 2 ≤ s) : (Scales.mk s).r ≤ Nat.log 2 s + 2 := by
  apply Nat.clog_le_of_le_pow
  rw [pow_succ]
  have h := Nat.lt_pow_succ_log_self (by decide : 1 < 2) s
  exact (show s + 2 ≤ 2^(Nat.log 2 s + 1) * 2 by omega)

theorem cap_bound (hn : n ≤ (1024 * Scale.factor * (Nat.log 2 s + 1))^2) :
    cap n ≤ 2^450 * (Scale.cube * (Nat.log 2 s + 1)) := by
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine (cap.square _).trans ((Nat.mul_le_mul_left _ hn).trans ?_)
  rw [mul_pow (1024 * Scale.factor), mul_pow (2^450), mul_pow Scale.cube,
    ← mul_assoc slopeSq, ← mul_assoc ((2^450)^2)]
  apply Nat.mul_le_mul_right
  rw [slopeSq, mul_pow, mul_mul_mul_comm, Scale.fourth_mul, ← pow_mul]
  omega

theorem e_bound (hn : n ≤ (1024 * Scale.factor * (Nat.log 2 s + 1))^2)
    (he : e^2 ≤ 256 * max Scale.floor n) :
    e ≤ 2^36 * (Scale.cube * (Nat.log 2 s + 1)) := by
  let a := Scale.cube * (Nat.log 2 s + 1)
  have hk : Scale.factor ≤ Scale.cube := Nat.le_self_pow (by decide : 3 ≠ 0) _
  have hf : Scale.factor ≤ a :=
    hk.trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have hu : max Scale.floor n ≤ (2^32 * a)^2 := by
    apply max_le
    · rw [Scale.floor_eq, mul_pow, ← pow_mul]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hf _)
    rw [mul_assoc] at hn
    exact hn.trans (Nat.pow_le_pow_left
      (Nat.mul_le_mul (by decide) (Nat.mul_le_mul_right _ hk)) _)
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  refine he.trans ((Nat.mul_le_mul_left _ hu).trans ?_)
  rw [mul_pow (2^32), mul_pow (2^36), ← mul_assoc]
  exact Nat.mul_le_mul_right (a^2) (by decide : 256*(2^32)^2 ≤ (2^36)^2)

theorem coarse_size (G : Type) [Group G] [Finite G] (hn : volume G ≤ (1024 * (Nat.log 2 s + 1))^2) :
    coarse G ≤ 2^472 * (Scale.cube * (Nat.log 2 s + 1)) := by
  have hm := peak.bound G
  have hc := cap_bound (hn.trans (Nat.pow_le_pow_left
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right _ Scale.factor_pos)) _))
  have hf := Scale.floor_le_cube
  have hk := Nat.le_mul_of_pos_right Scale.cube (show 0 < Nat.log 2 s + 1 by omega)
  unfold multiplier at hm
  unfold coarse slack multiplier
  omega

private theorem price_floor (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t) :
    2^560 * (Scale.cube * Nat.log 2 t) ≤ Alternating.price t + 2^560 * Scale.cube := by
  have hh := Alternating.lower_price ht h
  unfold multiplier Alternating.coefficient at hh
  rw [mul_assoc, mul_left_comm (Nat.log 2 t), mul_comm (Nat.log 2 t)] at hh
  have := Scale.cube_pos
  omega

private theorem large_floor (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t) :
    535 * Scale.cube ≤ Scale.cube * Nat.log 2 t := by
  have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) (Alternating.large ht h).le
  rw [mul_comm]
  exact Nat.mul_le_mul_left _ hl

theorem margin (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (hs : s ≤ t) (hb : b ≤ 2^480 * (Scale.cube * (Nat.log 2 s + 1))) :
    b + 3 ≤ Alternating.price t := by
  have hh := price_floor ht h
  have hl := large_floor ht h
  have hm := Nat.mul_le_mul_left Scale.cube (Nat.log_mono_right (b := 2) hs)
  have hk := Scale.cube_pos
  rw [mul_add Scale.cube, mul_one] at hb
  omega

theorem with_alt (ht : 5 ≤ t) (h : ¬ Alternating.TypeI t)
    (hs : s ≤ t) (hv : 5 ≤ v) (he : v^4 ≤ 2^40 * s^3)
    (hb : b ≤ 2^480 * (Scale.cube * (Nat.log 2 s + 1))) :
    Alternating.price v + b + 3 ≤ Alternating.price t := by
  have hh := price_floor ht h
  have hl := large_floor ht h
  have hm := Nat.mul_le_mul_left Scale.cube (Nat.log_mono_right (b := 2) hs)
  have hk := Scale.cube_pos
  rw [mul_add Scale.cube, mul_one] at hb
  have hv' := Nat.mul_le_mul_left Scale.cube (logarithm_gap hv he)
  rw [mul_left_comm _ 4, mul_add, mul_comm _ 43, mul_left_comm _ 3] at hv'
  have ha := Alternating.upper (show 2 ≤ v by omega)
  unfold multiplier Alternating.coefficient at ha
  rw [mul_left_comm (Nat.log 2 v+1), mul_comm (Nat.log 2 v+1),
    mul_add Scale.cube, mul_one] at ha
  omega

end GI.Height.Primitive
