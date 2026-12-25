module

public import GITheory.Group.Height.Giant.Selection
public import GITheory.FPT.Volume

@[expose] public section

/-!
# Least-index estimates from the explicit simple models

The group order bound here uses the pointwise alternatives of the
explicit classification.
-/

namespace GI.Height.Giant

open Simple

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {d t : ℕ}

variable (main : CFSG.Factors)

include main

theorem no_small_action (ho : ¬ 5 ≤ letters T) (ht : cutoff ≤ t)
    (hx : 15*t < 16*volume T) (hd : d ≤ t) (he : EmbedsSym d T) : False := by
  have hf := floor_cutoff.trans ht
  have hs' := CFSG.Scale.factor_le_floor
  have hu := main.classified_volume he ho (by omega)
  have hr := (Scales.mk d).r_pow_le he.two_le 4
  change (Scales.mk d).r^4 ≤ (2^(4^2)*4)*d at hr
  have hs := Nat.pow_le_pow_left hu 2
  rw [mul_pow,← pow_mul,← pow_mul,show 2*2 = 4 by rfl] at hs
  have hh := Nat.pow_le_pow_left hx.le 2
  rw [mul_pow,mul_pow] at hh
  have hp : cutoff*t ≤ t^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ ht
  have := Nat.mul_le_mul_right t cutoff_ge
  have := cutoff_ge.trans ht
  omega

theorem subgroup_gap (K : Subgroup T) (hk : K ≠ ⊤)
    (ho : ¬ 5 ≤ letters T) (ht : cutoff ≤ volume T) :
    volume T ≤ 2^20*(volume T - volume K)^2 := by
  have hw := floor_cutoff.trans ht
  have hs' := CFSG.Scale.factor_le_floor
  have hh := main.classified_volume (embedsSym_of_index K hk (le_refl _)) ho (by omega)
  let a := volume T - volume K
  have hi : K.index < 2^(a+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := 2^volume K)
    have he : a+1+volume K = volume T+1 := by
      unfold a
      have := volume.mono K
      omega
    rw [← pow_add,he,volume.simple T]
    exact lt_of_le_of_lt ((Nat.mul_le_mul_left _ (volume.bounds K).1).trans K.index_mul_card.le)
      (Nat.lt_pow_succ_log_self (by decide) _)
  have hr : (Scales.mk K.index).r ≤ a+2 := by
    apply (Nat.clog_le_iff_le_pow (by decide : 1 < 2)).mpr
    change K.index+2 ≤ 2^(a+1+1)
    rw [pow_succ]
    omega
  have hb := hh.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr 2))
  have ha : 2 ≤ a := by
    by_contra! ha
    have := hb.trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show a+2 ≤ 3 by omega) 2))
    have := cutoff_ge.trans ht
    omega
  have hf := hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show a+2 ≤ 2*a by omega) 2))
  rw [mul_pow,← mul_assoc] at hf
  exact hf

end GI.Height.Giant
