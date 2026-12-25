module

public import GITheory.FPT.Factors
public import GITheory.FPT.Scale
public import GITheory.Group.Height.Size

@[expose] public section

/-!
# Controlling the volume of a nonalternating factor

Only factors below a fixed volume can be sporadic. Consequently every factor
above this threshold retains the old degree estimate with identical constants.
-/

namespace GI.CFSG

open GI.Simple GI.Height

variable {T : Type} [Group T] [Finite T]

theorem Sporadic.volume_lt (h : Sporadic T) : volume T < Scale.factor :=
  lt_of_le_of_lt ((volume.le_log T).trans ((Nat.log_le_clog _ _).trans
    (Nat.clog_mono_right 2 h.order))) Scale.bits_lt

variable [IsSimpleGroup T] [Group.IsPerfect T] {d : ℕ}

theorem Factors.volume_cases (main : Factors) (hd : EmbedsSym d T) (ho : ¬ 5 ≤ letters T) :
    volume T < Scale.factor ∨ volume T ≤ 512^2 * (Scales.mk d).r^2 := by
  rcases main T with ht | hs
  · right
    have hu := size_bound hd ho (ht.imp_right (Or.imp_right ExceptionalFactor.bounded))
    rw [Scales.P, ← pow_mul, mul_comm] at hu
    exact (volume.le_log T).trans ((Nat.log_mono_right hu).trans
      (Nat.log_pow (by decide : 1 < 2) _).le)
  exact Or.inl hs.volume_lt

theorem Factors.classified_volume (main : Factors) (hd : EmbedsSym d T) (ho : ¬ 5 ≤ letters T)
    (hl : Scale.factor ≤ volume T) : volume T ≤ 512^2 * (Scales.mk d).r^2 :=
  (main.volume_cases hd ho).resolve_left hl.not_gt

/-- The uniform estimate for all factors including small ones. -/
theorem Factors.small_volume (main : Factors) (hd : EmbedsSym d T) (ho : ¬ 5 ≤ letters T) :
    volume T ≤ (1024 * Scale.factor * (Nat.log 2 d + 1))^2 := by
  rcases main.volume_cases hd ho with hs | hu
  · exact hs.le.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 1024)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
        (Nat.le_self_pow (by decide : 2 ≠ 0) _)))
  have hr : (Scales.mk d).r ≤ Nat.log 2 d + 2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have he := Nat.lt_pow_succ_log_self (by decide : 1 < 2) d
    have hd2 := hd.two_le
    exact (show d + 2 ≤ 2^(Nat.log 2 d + 1) * 2 by omega)
  rw [← mul_pow] at hu
  exact hu.trans (Nat.pow_le_pow_left ((by omega : 512 * (Scales.mk d).r ≤
    1024 * (Nat.log 2 d + 1)).trans (Nat.mul_le_mul_right _
      (Nat.le_mul_of_pos_right _ Scale.factor_pos))) _)

/-! ## Specialization to the classification in local models -/

theorem volume_cases (main : CFSG) (hd : EmbedsSym d T) (ho : ¬ 5 ≤ letters T) :
    volume T < Scale.factor ∨ volume T ≤ 512^2 * (Scales.mk d).r^2 :=
  main.factors.volume_cases hd ho

theorem classified_volume (main : CFSG) (hd : EmbedsSym d T) (ho : ¬ 5 ≤ letters T)
    (hl : Scale.factor ≤ volume T) : volume T ≤ 512^2 * (Scales.mk d).r^2 :=
  main.factors.classified_volume hd ho hl

theorem small_volume (main : CFSG) (hd : EmbedsSym d T) (ho : ¬ 5 ≤ letters T) :
    volume T ≤ (1024 * Scale.factor * (Nat.log 2 d + 1))^2 :=
  main.factors.small_volume hd ho

end GI.CFSG
