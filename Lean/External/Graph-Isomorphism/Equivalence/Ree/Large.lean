module

public import Equivalence.Fields
public import Equivalence.Ree.LargeGeneration

@[expose] public section

/-!
# The large Ree and Tits entries

Both catalogue entries use the derived central quotient of the fixed
group. We choose exactly the ambient derived subgroup permitted by the
local interface. No simplicity assertion about the full group over the
two-element field is needed.
-/

noncomputable section

namespace GI.Equivalence.Ree

open _root_.CFSG.Blueprint.Chevalley _root_.CFSG.LieType.Chevalley
open _root_.CFSG.LieType.Ree _root_.CFSG.LieType.Ree.ReeTag
open _root_.CFSG.Blueprint

variable {T : Type} [Group T] {p f a : ℕ}

theorem wilson_cover (h : ReeTitsRelationModel T .F4 reeF4Perm reeF4Long 2 (2*a+1) a) :
    Simple.LargeRee.{0,0} T := by
  obtain ⟨K, _, _, hK, ⟨e⟩⟩ := h
  let _ : CharP K 2 := Maroti.charP_of_card_eq Nat.prime_two (by omega) hK
  let H := Wilson.group (iterateFrobeniusEquiv K 2 (a+1))
  have w : T ≃* DerivedCentralQuotient (F4.reeGamma K a) := e.trans (by
    erw [reeGamma_eq_reeFixedGroup (t := .F4)]
    exact MulEquiv.refl _)
  let d : ↥⁅F4.reeGamma K a, F4.reeGamma K a⁆ ≃* ↥⁅H, H⁆ :=
    (derivedEquiv (Large.fixedEquiv hK)).trans (derivedEquiv (MulEquiv.refl H)).symm
  exact ⟨a, K, inferInstance, inferInstance, inferInstance, hK, ⁅H, H⁆, le_rfl,
    Subgroup.commutator_le_self H, central_cover d w⟩

theorem large (h : ReeTitsModel T .twistedF4 p f) : Simple.LargeRee.{0,0} T := by
  obtain ⟨hadm, a, rfl, h⟩ := h
  obtain rfl : p = 2 := hadm.2.2.2.1
  exact wilson_cover (a := a) h

theorem tits (h : ReeTitsModel T .Tits p f) : Simple.LargeRee.{0,0} T := by
  obtain ⟨hadm, a, rfl, h⟩ := h
  obtain rfl : p = 2 := hadm.2.2.2.1
  exact wilson_cover (a := a) h

end GI.Equivalence.Ree
