module

public import GITheory.Group.Height.Outer.Geck.Mixed.Length

@[expose] public section

/-!
# The coefficient identity for any reduced integral root pairing

The products for the two paths around a root diamond agree. If the
simple roots are orthogonal, both factors agree separately. Otherwise
the initial coefficients vanish and the final coefficients vanish
together by the comparison of lengths.
-/

namespace GI.Geck.Bruhat.Mixed

open RootPairing Set

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} {b : P.Base} [Finite ι] [P.IsReduced]
  {i j k l m : ι}

theorem diamond (hi : i ∈ b.support) (hj : j ∈ b.support) (hij : i ≠ j)
    (hl : P.root k + P.root i = P.root l)
    (hm : P.root k - P.root j = P.root m)
    (hk : P.root k + P.root i - P.root j ∈ range P.root) :
    (P.chainBotCoeff i m + 1) * (P.chainTopCoeff j k + 1) =
      (P.chainTopCoeff j l + 1) * (P.chainBotCoeff i k + 1) := by
  let := P.indexNeg
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  obtain ⟨n,hn⟩ := hk
  have hn₁ : P.root n = P.root m + P.root i := by rw [hn,← hm]; abel
  have hn₂ : P.root n = P.root l - P.root j := by rw [hn,hl]
  have hneg : P.root (-m) = P.root (-k) + P.root j := by
    simp only [indexNeg_neg,root_reflectionPerm,reflection_apply_self]
    rw [← hm]
    abel
  have hneg' : P.root (-l) = P.root (-k) - P.root i := by
    simp only [indexNeg_neg,root_reflectionPerm,reflection_apply_self]
    rw [← hl]
    abel
  have hneg'' : P.root (-n) = P.root (-l) + P.root j := by
    simp only [indexNeg_neg,root_reflectionPerm,reflection_apply_self]
    rw [hn₂]
    abel
  have h₁ := no_three hi hj hij hl.symm hm.symm hn₁
  have h₂ := no_three hj hi hij.symm hneg hneg' hneg''
  obtain ⟨hki,hki',hbk⟩ := short_string h₁ hl.symm
  obtain ⟨-,hmi,hbm⟩ := short_string h₁ hn₁
  obtain ⟨-,hkj,htk⟩ := short_string_sub h₂ hm.symm
  obtain ⟨hlj,-,htl⟩ := short_string_sub h₂ hn₂
  rw [hbk,hbm,htk,htl]
  have em : P.pairingIn ℤ m i = P.pairingIn ℤ k i - P.pairingIn ℤ j i := by
    have eq (u v : ι) : P.pairingIn ℤ u v = P.pairing u v := P.algebraMap_pairingIn ℤ u v
    simp only [eq,← P.root_coroot'_eq_pairing,← hm,map_sub]
  have el : P.pairingIn ℤ l j = P.pairingIn ℤ k j + P.pairingIn ℤ i j :=
    pairingIn_eq_add_of_root_eq_add hl.symm
  rcases (b.pairingIn_le_zero_of_ne hij hi hj).eq_or_lt with horth | hlt
  · have horth' := P.pairingIn_eq_zero_iff.mp horth
    rw [em,el,horth,horth',sub_zero,add_zero,mul_comm]
  have hlt' := (P.pairingIn_lt_zero_iff ℤ).mp hlt
  have ha : P.pairingIn ℤ k i ≠ 0 := by omega
  have hb : P.pairingIn ℤ k j ≠ 0 := by omega
  have iff₀ : P.pairingIn ℤ m i = 0 ↔ P.pairingIn ℤ l j = 0 := by
    constructor
    · intro hz
      have e : P.pairingIn ℤ k i = P.pairingIn ℤ j i := by omega
      have := equal_pairing hlt e hkj ⟨m,hm.symm⟩
      omega
    · intro hz
      have e : P.pairingIn ℤ (-k) j = P.pairingIn ℤ i j := by
        simp only [indexNeg_neg,pairingIn_reflectionPerm_self_left]
        omega
      have e' : P.pairingIn ℤ (-k) i ≤ 2 := by
        simp only [indexNeg_neg,pairingIn_reflectionPerm_self_left]
        omega
      have := equal_pairing hlt' e e' ⟨-l,hneg'⟩
      simp only [indexNeg_neg,pairingIn_reflectionPerm_self_left] at this
      omega
  simp [ha,hb,iff₀]

end GI.Geck.Bruhat.Mixed
