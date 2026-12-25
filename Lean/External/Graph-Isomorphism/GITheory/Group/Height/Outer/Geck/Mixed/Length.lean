module

public import GITheory.Group.Height.Outer.Geck.Mixed.Strings

@[expose] public section

/-!
# Comparing lengths at a corner

If two roots have equal pairing against a third direction and one
has pairing minus one against the other direction, integrality rules
out a strict increase in length.
-/

namespace GI.Geck.Bruhat.Mixed

open RootPairing Set

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
  {P : RootPairing ι ℤ M N} [Finite ι] [P.IsReduced] {i j k : ι}

private theorem length_obstruction {a b c : ℤ} (ha : 0 < a) (hb : a < b)
    (h : c * b = -a) : False := by
  by_cases hc : c < 0
  · have hc' : c ≤ -1 := by omega
    have := mul_le_mul_of_nonneg_right hc' (show 0 ≤ b by omega)
    nlinarith
  · have := mul_nonneg (show 0 ≤ c by omega) (show 0 ≤ b by omega)
    omega

theorem equal_pairing (hij : P.pairingIn ℤ i j < 0)
    (he : P.pairingIn ℤ k i = P.pairingIn ℤ j i)
    (hkj : P.pairingIn ℤ k j ≤ 2)
    (hm : P.root k - P.root j ∈ range P.root) :
    P.pairingIn ℤ k j + P.pairingIn ℤ i j ≤ 0 := by
  by_contra! h
  have h₁ : P.pairingIn ℤ i j = -1 := by omega
  have h₂ : P.pairingIn ℤ k j = 2 := by omega
  have : Module.IsReflexive ℤ M := .of_isPerfPair P.toLinearMap
  have : HasUniqueDiv M := .of_isTorsionFree ℤ M
  obtain ⟨hne,hn⟩ := (IsReduced.linearIndependent_iff _).mp
    (P.linearIndependent_of_sub_mem_range_root hm)
  let := Fintype.ofFinite ι
  let B := P.posRootForm ℤ
  have hlt : B.rootLength j < B.rootLength k :=
    B.rootLength_lt_of_pairingIn_notMem (P.root.injective.ne hne) hn (by norm_num [h₂])
  have hmul : P.pairingIn ℤ i k * B.rootLength k = -B.rootLength j := by
    rw [← B.pairingIn_mul_eq_pairingIn_mul_swap i k,he,
      B.pairingIn_mul_eq_pairingIn_mul_swap i j,h₁,neg_one_mul]
  exact length_obstruction (B.rootLength_pos j) hlt hmul

end GI.Geck.Bruhat.Mixed
