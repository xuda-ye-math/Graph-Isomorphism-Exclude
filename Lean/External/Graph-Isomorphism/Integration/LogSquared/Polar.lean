module

public import GITheory.LogSquared.Models.PolarFacts
public import CFSG.RankThree.PerfectCover.HopfFormula
public import CFSG.RankThree.PerfectCover.HopfCentralCoversSetup
public import CFSG.LieType.Steinberg.CentralExt.OrthogonalTwoMultiplier
public import CFSG.LieType.Steinberg.CentralExt.SpinMinusThree
public import CFSG.LieType.Steinberg.CentralExt.SpinPlusThree
public import CFSG.LieType.Steinberg.CentralExt.SpinOddThree
public import CFSG.LieType.Steinberg.CentralExt.PerfectCover
public import CFSG.LieType.Steinberg.CentralExt.POmegaPlusMultiplier
public import CFSG.LieType.Steinberg.CentralExt.POmegaMinusMultiplier
public import CFSG.LieType.Steinberg.CentralExt.POmegaOddMultiplier

@[expose] public section
set_option autoImplicit false

open CFSG.LieType.Steinberg.CentralExt
open CFSG.RankThree.PerfectCover CFSG.Open

/-!
# Four elements suffice for the kernel over each large projective orthogonal group

Use the Hopf multiplier, including the small-field results. Perfectness
of the covering group is essential for surjectivity onto the kernel.
-/

namespace GI.LogSquared.Models
open _root_.CFSG.Blueprint

theorem via_multiplier {S M : Type} [Group S] [Group M]
    (h : Nonempty (griessHopfMultiplier S ≃* M))
    (hM : 0 < Nat.card M ∧ Nat.card M ≤ 4) : SmallCentralKernel S := by
  intro H _ _ _ q hq hc
  obtain ⟨e⟩ := h
  have : Finite M := (Nat.card_pos_iff.mp hM.1).2
  let a := e.symm.trans (hopfMultiplierEquivGriess S)
  exact (Nat.card_le_card_of_surjective _
    ((hopfMultiplierToKer_surjective q hq hc).comp a.surjective)).trans hM.2

theorem cyclic_count (m : ℕ) : Nat.card (Multiplicative (ZMod m)) = m :=
  (Nat.card_congr (Multiplicative.toAdd : Multiplicative (ZMod m) ≃ ZMod m)).trans
    (Nat.card_zmod m)

theorem plus_count (n p f : ℕ) :
    let M := Multiplier.generic StatedLieTag.POmegaPlus n p f
    0 < Nat.card M ∧ Nat.card M ≤ 4 := by
  simp only [Multiplier.generic,Nat.card_prod,cyclic_count,Multiplier.genericOrders]
  split
  · decide
  split
  · decide
  simp only [mul_one]
  exact ⟨Nat.gcd_pos_of_pos_left _ (by decide),Nat.gcd_le_left _ (by decide)⟩

variable {K : Type} [Field K] [Finite K] {n : ℕ}

theorem native_plus (hn : 5 ≤ n) :
    SmallCentralKernel (StatedProj (StatedOmega (StatedQuadPlus n K))) := by
  let _ := Fintype.ofFinite K
  obtain ⟨p,_,f,_,hf⟩ := FiniteField.card' K
  rw [← Nat.card_eq_fintype_card] at hf
  intro H _ _ _ q hq hc
  refine via_multiplier ?_ (plus_count n p f) q hq hc
  have hl : 1 < Nat.card K := Finite.one_lt_card
  by_cases h : Nat.card K = 2
  · exact (OrthogonalTwo.pomegaPlus_two_hopfMultiplier hn hf h).2
  by_cases h' : Nat.card K = 3
  · exact (SpinPlusClosed.pomegaPlus_three_hopfMultiplier (by omega : 4 ≤ n) hf h').2
  exact (SpinPlusClosed.pomegaPlus_hopfMultiplier (by omega : 3 ≤ n) hf (by omega)).2

theorem native_minus {b c : K} (hn : 5 ≤ n) (hirr : ∀ s : K, s^2+b*s+c ≠ 0) :
    SmallCentralKernel (StatedProj (StatedOmega (StatedQuadMinus n K b c))) := by
  let _ := Fintype.ofFinite K
  obtain ⟨p,_,f,_,hf⟩ := FiniteField.card' K
  rw [← Nat.card_eq_fintype_card] at hf
  intro H _ _ _ q hq hc
  refine via_multiplier (M := Multiplicative (ZMod (Nat.gcd 4 ((p^(f : ℕ))^n+1)))) ?_ ?_ q hq hc
  · have hl : 1 < Nat.card K := Finite.one_lt_card
    by_cases h : Nat.card K = 2
    · exact (OrthogonalTwo.pomegaMinus_two_hopfMultiplier (by omega : 4 ≤ n) hirr hf h).2
    by_cases h' : Nat.card K = 3
    · exact (SpinMinusClosed.pomegaMinus_three_hopfMultiplier hn hirr hf h').2
    exact (SpinMinusClosed.pomegaMinus_hopfMultiplier (by omega : 4 ≤ n) hirr hf (by omega)).2
  rw [cyclic_count]
  exact ⟨Nat.gcd_pos_of_pos_left _ (by decide),Nat.gcd_le_left _ (by decide)⟩

theorem native_odd (hn : 5 ≤ n) (h2 : (2 : K) ≠ 0) (ho : Odd (Nat.card K)) :
    SmallCentralKernel (StatedProj (StatedOmega (StatedQuadOdd n K))) := by
  intro H _ _ _ q hq hc
  refine via_multiplier (M := Multiplicative (ZMod 2)) ?_ (by rw [cyclic_count]; decide) q hq hc
  have hl : 1 < Nat.card K := Finite.one_lt_card
  obtain ⟨s,hs⟩ := ho
  by_cases h : Nat.card K = 3
  · exact (SpinOddClosed.pomegaOdd_three_hopfMultiplier h (by omega : 4 ≤ n)).2
  exact (SpinOddClosed.pomegaOdd_hopfMultiplier h2 (by omega : 3 ≤ n) (by omega)).2

theorem native_polar : PolarFacts := ⟨native_plus,native_minus,native_odd⟩

end GI.LogSquared.Models
