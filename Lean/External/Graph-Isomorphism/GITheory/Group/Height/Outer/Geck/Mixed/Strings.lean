module

public import GITheory.Group.Height.Outer.Geck.Mixed.Exclude

@[expose] public section

/-!
# Local root strings

Only the two directions of the diamond are needed. In each direction
the relevant strings have length at most two, measured in steps.
-/

namespace GI.Geck.Bruhat.Mixed

open RootPairing Set

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} [Finite ι] [P.IsReduced] {i k l : ι}

theorem short_string (h : ∀ x, P.pairingIn ℤ x i ≠ 3)
    (hl : P.root l = P.root k + P.root i) :
    -2 ≤ P.pairingIn ℤ k i ∧ P.pairingIn ℤ k i ≤ 0 ∧
    P.chainBotCoeff i k = if P.pairingIn ℤ k i = 0 then 1 else 0 := by
  have hk : P.root i + P.root k ∈ range P.root := ⟨l,by rw [hl,add_comm]⟩
  have hi := P.linearIndependent_of_add_mem_range_root' hk
  have ht := P.one_le_chainTopCoeff_of_root_add_mem hk
  have hb := P.chainBotCoeff_add_chainTopCoeff_le_three (i := i) (j := k)
  have he := P.chainBotCoeff_sub_chainTopCoeff hi
  have hs := P.chainBotCoeff_add_chainTopCoeff_eq_pairingIn_chainTopIdx hi
  have hx := h (P.chainTopIdx i k)
  split <;> omega

theorem short_string_sub (h : ∀ x, P.pairingIn ℤ x i ≠ 3)
    (hl : P.root l = P.root k - P.root i) :
    0 ≤ P.pairingIn ℤ k i ∧ P.pairingIn ℤ k i ≤ 2 ∧
    P.chainTopCoeff i k = if P.pairingIn ℤ k i = 0 then 1 else 0 := by
  let := P.indexNeg
  have e : P.root (-l) = P.root (-k) + P.root i := by
    simp only [indexNeg_neg,root_reflectionPerm,reflection_apply_self]
    rw [hl]
    abel
  obtain ⟨ha,hb,hc⟩ := short_string h e
  simp only [indexNeg_neg,pairingIn_reflectionPerm_self_left,neg_eq_zero,
    chainBotCoeff_reflectionPerm_right] at ha hb hc
  exact ⟨by omega,by omega,hc⟩

end GI.Geck.Bruhat.Mixed
