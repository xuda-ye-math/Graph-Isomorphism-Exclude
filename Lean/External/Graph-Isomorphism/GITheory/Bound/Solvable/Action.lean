module

public import GITheory.Bound.Solvable.Cocycle
public import GITheory.Group.Maps.Derived
public import GITheory.Group.Services.Chief

@[expose] public section

/-!
# Testing the conjugation image of a normal section

Let D be the stable term of the derived series. The conjugation image
on U/B is solvable exactly when [D,U] is contained in B. A perfect
nontrivial section never passes. Every cyclic section passes, even
inside a nonsolvable cover.
-/

namespace GI.Faithful.Layer

open Subgroup ChiefStep

variable {G : Type} [Group G] (M : Subgroup G) [M.Normal]

abbrev conjugation : G →* MulAut M := MulAut.conjNormal

def SolvableAction := Group.IsSolvable (conjugation M).range

theorem solvableAction_of_solvable [Group.IsSolvable G] :
    SolvableAction M := Group.isSolvable_of_surjective (conjugation M).rangeRestrict_surjective

theorem solvableAction_of_cyclic [IsCyclic M] : SolvableAction M := by
  have : Group.IsSolvable (MulAut M) := Group.isSolvable_of_comm fun a b =>
    (IsCyclic.mulAutMulEquiv M).injective (by rw [map_mul,map_mul,mul_comm])
  unfold SolvableAction
  infer_instance

theorem conjugation_kernel : (conjugation M).ker = centralizer (M : Set G) :=
  GI.Simple.conjugation_kernel (MulEquiv.refl M)

theorem action_criterion [Finite G] {k : ℕ} (hc : Nat.card G ≤ 2^k) :
    SolvableAction M ↔ ⁅Subgroup.derivedSeries G k,M⁆ = ⊥ := by
  have hφ := (conjugation M).rangeRestrict_surjective
  have ht := (Nat.card_le_card_of_surjective _ hφ).trans hc
  rw [SolvableAction,isSolvable_iff_at_bound ht,← Subgroup.map_derivedSeries_eq hφ,Subgroup.map_eq_bot_iff,
    MonoidHom.ker_rangeRestrict,conjugation_kernel,commutator_eq_bot_iff_le_centralizer]

theorem action_imperfect [Finite G] [Nontrivial M] (h : SolvableAction M) :
    ¬ Group.IsPerfect M := by
  intro hp
  have hm : M ≤ Subgroup.derivedSeries G (Nat.card G) := by
    have he := Subgroup.map_derivedSeries_le_derivedSeries M.subtype (Nat.card G)
    rwa [hp.derivedSeries_eq_top,Subgroup.map_top,Subgroup.subtype_range] at he
  have ht := (action_criterion M (Nat.lt_two_pow_self (n := Nat.card G)).le).mp h
  have hle := commutator_mono hm (le_refl M)
  rw [ht,isPerfect_iff.mp hp] at hle
  exact (nontrivial_iff_ne_bot M).mp inferInstance (bot_unique hle)

variable {B U : Subgroup G} [B.Normal] [U.Normal]

def SolvableSection (B U : Subgroup G) [B.Normal] [U.Normal] : Prop :=
  let _ := section_normal (B := B) (U := U)
  SolvableAction (sectionGroup B U)

theorem section_criterion [Finite G] {k : ℕ} (hc : Nat.card G ≤ 2^k) :
    SolvableSection B U ↔ ⁅Subgroup.derivedSeries G k,U⁆ ≤ B := by
  let _ := section_normal (B := B) (U := U)
  let q := QuotientGroup.mk' B
  have hq := QuotientGroup.mk'_surjective B
  have ht := (Nat.card_le_card_of_surjective q hq).trans hc
  have he := action_criterion (sectionGroup B U) ht
  change _ ↔ ⁅_,U.map q⁆ = _ at he
  rw [← Subgroup.map_derivedSeries_eq hq,← map_commutator,Subgroup.map_eq_bot_iff,QuotientGroup.ker_mk'] at he
  exact he

theorem section_of_prime (hp : (Nat.card (sectionGroup B U)).Prime) :
    SolvableSection B U := by
  let _ := section_normal (B := B) (U := U)
  have : Fact (Nat.card (sectionGroup B U)).Prime := ⟨hp⟩
  have : IsCyclic (sectionGroup B U) := isCyclic_of_prime_card rfl
  exact solvableAction_of_cyclic _

end GI.Faithful.Layer
