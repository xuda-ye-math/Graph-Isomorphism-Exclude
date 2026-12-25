module

public import GITheory.Group.Height.Outer.Local
public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

@[expose] public section

/-!
# Outer groups from an automorphism subgroup of index at most four

The third derived subgroup acts trivially on the cosets. One more
commutator therefore suffices if the subgroup acts abelianly modulo
inner automorphisms. The subgroup need not be normal or contain the
inner automorphisms.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Simple
open scoped commutatorElement

/-- The sign, the alternating quotient by the Klein four group, and the
Klein four group account for the three steps in degree four. -/
theorem perm_derived_three {X : Type*} [Finite X] (h : Nat.card X ≤ 4) :
    Subgroup.derivedSeries (Equiv.Perm X) 3 = ⊥ := by
  classical
  let := Fintype.ofFinite X
  have ha : IsMulCommutative (commutator (alternatingGroup X)) := by
    rcases Nat.le_succ_iff.mp h with h|h
    · have := alternatingGroup.isMulCommutative_of_card_le_three h
      infer_instance
    rw [← alternatingGroup.kleinFour_eq_commutator h]
    exact (alternatingGroup.kleinFour_isKleinFour h).isMulCommutative
  have h₁ : Subgroup.derivedSeries (Equiv.Perm X) 1 ≤
      (⊤ : Subgroup (alternatingGroup X)).map (alternatingGroup X).subtype := by
    rw [Subgroup.map_top,Subgroup.range_subtype]
    exact alternatingGroup.commutator_perm_le
  have h₂ : Subgroup.derivedSeries (Equiv.Perm X) 2 ≤
      (commutator (alternatingGroup X)).map (alternatingGroup X).subtype :=
    Subgroup.commutator_le_map_commutator h₁ h₁
  have h₃ := Subgroup.commutator_le_map_commutator h₂ h₂
  rw [Subgroup.commutator_self_eq_bot_iff.mpr ha,Subgroup.map_bot] at h₃
  exact le_bot_iff.mp h₃

theorem derived_three_le_of_index {G : Type*} [Group G] [Finite G]
    (U : Subgroup G) (h : U.index ≤ 4) : Subgroup.derivedSeries G 3 ≤ U := by
  rw [U.index_eq_card] at h
  have hk := Subgroup.map_derivedSeries_le_derivedSeries (MulAction.toPermHom G (G ⧸ U)) 3
  rw [perm_derived_three h,le_bot_iff,Subgroup.map_eq_bot_iff,← U.normalCore_eq_ker] at hk
  exact hk.trans U.normalCore_le

section

variable {T : Type*} [Group T] [Finite T] (U : Subgroup (MulAut T)) (h : U.index ≤ 4)
    (hc : ∀ a ∈ U, ∀ b ∈ U, ⁅a,b⁆ ∈ inner T)

include h hc

theorem derived_of_index : Subgroup.derivedSeries (Outer T) 4 = ⊥ := by
  have hu := derived_three_le_of_index U h
  rw [← Subgroup.map_derivedSeries_eq (QuotientGroup.mk'_surjective (inner T)),
    Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk',Subgroup.derivedSeries_succ]
  exact Subgroup.commutator_le.mpr fun a ha b hb => hc a (hu ha) b (hu hb)

theorem solvable_of_index : Group.IsSolvable (Outer T) :=
  (Group.isSolvable_def _).mpr ⟨4,derived_of_index U h hc⟩

end

variable {T : Type} [Group T] [Finite T] (U : Subgroup (MulAut T)) (h : U.index ≤ 4)
    (hc : ∀ a ∈ U, ∀ b ∈ U, ⁅a,b⁆ ∈ inner T)

include h hc

theorem height_of_index : height (Outer T) ≤ 4 :=
  height.le_iff.mpr (At.derived (derived_of_index U h hc))

theorem fits_of_index : Fits T 4 :=
  Fits.of_derived (derived_of_index U h hc)

theorem low_of_index : Low T :=
  ⟨4,(show 4^2 ≤ 256*2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)),fits_of_index U h hc⟩

end GI.Height.OuterBudget.Symp
