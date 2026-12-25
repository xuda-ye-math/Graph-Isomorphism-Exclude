module

public import GIReduce.Bound.Height.Rows.Faithful
public import GIReduce.Table.Fixed.Estimates.Radical.Threshold

@[expose] public section

/-!
# Size of each displayed simple factor

Only the order estimate on nonalternating, nonprojective simple
groups enters this bound. Every construction of the action remains
independent of that estimate.
-/

namespace GI.Faithful.Rows.Alphabet

open GI.Height GI.Simple GI.Tables.Fixed.Recognition

variable {T : Type} [Group T] [DecidableEq T] (a : Alphabet T)

theorem small_card (h : letters T < 9) : a.points.length = Nat.card T := by
  let f : T → a.Index := fun t => a.lookup {t} ((a.small h _).mpr ⟨t,rfl⟩)
  have he (t : T) : a.points.get (f t) = {t} := a.at_lookup _ _
  have hi : Function.Injective f := fun t u hu => Finset.singleton_injective
    ((he t).symm.trans ((congrArg a.points.get hu).trans (he u)))
  have hs : Function.Surjective f := by
    intro i
    obtain ⟨t,ht⟩ := (a.small h _).mp (a.points.get_mem i)
    exact ⟨t,a.nodup.injective_get ((he _).trans ht.symm)⟩
  exact (Nat.card_fin _).symm.trans (Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩).symm)

theorem large_card (h : 9 ≤ letters T) : a.points.length = letters T := by
  obtain ⟨e⟩ := (letters_mem (by omega : 5 ≤ letters T)).2
  obtain ⟨z,hm,he⟩ := a.large _ h e
  rw [he,hm.degree]

theorem positive : 0 < a.points.length := by
  by_cases h : letters T < 9
  · have ht := (a.small h _).mpr ⟨(1 : T),rfl⟩
    exact List.length_pos_of_mem ht
  rw [a.large_card (by omega)]
  omega

variable [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {d c : ℕ}

theorem size (hc : ExceptionalOrder.{0} d c) (h : EmbedsSym d T) :
    a.points.length ≤ (Scales.mk d).P ^ sparseExponent c 0 := by
  by_cases ha : NaturalAlternating T
  · obtain ⟨v,hv,⟨e⟩⟩ := ha
    have he := letters_eq (by omega) e
    have ht : 2 * Nat.card T = v.factorial := by
      simpa only [Fintype.card_fin] using model_card
        (show 5 ≤ Fintype.card (Fin v) by rw [Fintype.card_fin]; omega) e
    by_cases hs : letters T < 9
    · rw [a.small_card hs]
      have hh := (Nat.factorial_le (show v ≤ 8 by omega)).trans
        (by decide : Nat.factorial 8 ≤ 2^16)
      exact (show Nat.card T ≤ 2^16 by omega).trans
        ((Nat.pow_le_pow_left (Scales.mk d).two_le_P _).trans
          (Nat.pow_le_pow_right (Scales.mk d).P_pos (by unfold sparseExponent; omega)))
    rw [a.large_card (by omega),he]
    obtain ⟨q,hq⟩ := h
    have hk := Nat.card_le_card_of_injective _ hq
    rw [Nat.card_perm,Nat.card_fin] at hk
    have hw : v ≤ d+2 := by
      by_contra! hn
      have hl := (Nat.factorial_lt (by omega : 0 < d+2)).mpr hn
      have hu : 2 * d.factorial ≤ (d+2).factorial := by
        rw [Nat.factorial_succ]
        exact Nat.mul_le_mul (by omega) (Nat.factorial_le (Nat.le_succ _))
      omega
    exact hw.trans ((Scales.mk d).degree_le_P.trans (Nat.le_self_pow
      (by unfold sparseExponent; omega) _))
  rw [a.small_card (by
    by_contra! hs
    exact ha ⟨_,le_trans (by decide : 7 ≤ 9) hs,(letters_mem (by omega : 5 ≤ letters T)).2⟩)]
  exact hc.small h ha

end GI.Faithful.Rows.Alphabet

