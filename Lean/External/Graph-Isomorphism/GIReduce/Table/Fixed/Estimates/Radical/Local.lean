module

public import GIReduce.Table.Fixed.Estimates.Radical.Marked
public import GIReduce.Table.Fixed.Estimates.Radical.Threshold

@[expose] public section

/-!
# Local label order, separated from the degree threshold

An order estimate on automorphism groups gives a quadratic logarithm
in the local price exponent. With no automorphism estimate the same
labels can be used at a fourth power logarithm. The number of label
points is unchanged.
-/

namespace GI.Tables.Fixed.Radical

open GI.Simple

def LocalCap (d a u : ℕ) : Prop :=
  ∀ (T : Type) [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T],
    EmbedsSym d T → Nat.card T ≤ (Scales.mk d).P ^ sparseExponent a 0 →
      Nat.card (MulAut T) ≤ 2 ^ u

def narrow (d a : ℕ) := Nat.clog 2 ((Scales.mk d).P ^ (sparseExponent a 0 + 1))

def fourth (d a : ℕ) := (Scales.mk d).r ^ 4 * (sparseExponent a 0) ^ 2

variable {d a u v : ℕ}

theorem LocalCap.mono (h : LocalCap d a u) (hu : u ≤ v) : LocalCap d a v :=
  fun T _ _ _ _ hd ht => (h T hd ht).trans (Nat.pow_le_pow_right (by decide) hu)

theorem LocalCap.narrow_bound (h : ExceptionalAut.{0} d a) : LocalCap d a (narrow d a) := by
  intro T _ _ _ _ hd ht
  apply le_trans _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  by_cases ho : NaturalAlternating T
  · obtain ⟨n,hn,⟨e⟩⟩ := ho
    have hi : Nat.card (inner T) ≤ Nat.card T :=
      Nat.card_le_card_of_surjective _ MulAut.conj.rangeRestrict_surjective
    have hw : Nat.card (Outer T) = 2 :=
      (Nat.card_congr (outerCongr e).toEquiv).trans
        (alternating_outer_card (by rwa [Nat.card_fin]))
    rw [Subgroup.card_eq_card_quotient_mul_card_subgroup (inner T),pow_succ']
    exact Nat.mul_le_mul (hw.le.trans (Scales.mk d).two_le_P) (hi.trans ht)
  exact (h.small hd ho).trans (Nat.pow_le_pow_right (Scales.mk d).P_pos (Nat.le_succ _))

theorem LocalCap.fourth_bound : LocalCap d a (fourth d a) := by
  intro _ _ _ _ _ _ h
  rw [fourth,pow_mul]
  exact aut_fourth h

end GI.Tables.Fixed.Radical
