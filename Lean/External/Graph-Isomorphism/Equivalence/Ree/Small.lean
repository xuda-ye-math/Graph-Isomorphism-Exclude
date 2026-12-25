module

public import Equivalence.Ree.SmallGeneration
public import CFSG.LieType.Ree.SmallReeModelSchreier

@[expose] public section

/-!
# The small Ree catalogue entry

The admissibility restriction excludes the exceptional parameter q = 3.
In this range AxiomMath proves that the fixed group is perfect and
centerless. Its derived central quotient is therefore the same group.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open _root_.CFSG.Blueprint

theorem small {T : Type} [Group T] {p f : ℕ}
    (h : ReeTitsModel T .twistedG2 p f) : Simple.SmallRee.{0,0} T := by
  obtain ⟨hadm, a, rfl, K, _, _, hK, ⟨e⟩⟩ := h
  obtain rfl : p = 3 := hadm.2.2.2.1
  have hf : 3 ≤ 2*a+1 := hadm.2.2.2.2.2
  let _ : CharP K 3 := Maroti.charP_of_card_eq Nat.prime_three (by omega) hK
  have w : T ≃* DerivedCentralQuotient (G2.reeGamma K a) := e.trans (by
    erw [reeGamma_eq_reeFixedGroup (t := .G2)]
    exact MulEquiv.refl _)
  obtain ⟨d⟩ := nonempty_derivedCentralQuotient_mulEquiv_reeGamma_G2 (by omega) hK
  exact ⟨a, K, inferInstance, inferInstance, inferInstance, hK,
    ⟨(Small.fixedEquiv hK).symm.trans (w.trans d).symm⟩⟩

end GI.Equivalence.Ree
