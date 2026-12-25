module

public import GIReduce.LogSquared.Positions.TreeCutMinimal

@[expose] public section

/-!
# Single-coordinate factorization after removal of pure translations
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open Blocks.Sections
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (E : Equation F G V) {B : Submodule F V} (hb : E.linear.Stable B)
open GI.LogSquared.Classical.Natural

open GI.Vector.Affine
variable [Finite G] [Finite V] (hs : E.linear.Simple) (hn : ¬ Principal E.linear E.delta)

open scoped commutatorElement
variable (desc : ∀ g ∈ E.linear.left.ker, E.delta g = 0)

omit [Finite G] [Finite V] in
include desc in
theorem quiet_of_kills (A : Subgroup G) (h : Kills E.linear A) :
    Silent E.linear E.delta A :=
  ⟨h,fun g hg => desc g (MonoidHom.mem_ker.mpr ((E.linear.left_eq_one g).mpr (h g hg)))⟩

include hs hn desc in
theorem quiet_solvable (A : Subgroup G) [A.Normal] (sol : Group.IsSolvable A) :
    Silent E.linear E.delta A := by
  by_cases h : A = ⊥
  · rw [h]
    exact silent_bot E
  have lt := GI.Service.strict_derived A h
  have sd : Group.IsSolvable (⁅A,A⁆ : Subgroup G) :=
    Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective lt.le)
  have hq := quiet_solvable ⁅A,A⁆ sd
  apply quiet_of_kills E desc
  by_contra hk
  have hz := noFixed hs hk
  apply noncommuting E.law hn hz (semisimple_normal hs A) hz
  apply hq.commutes E.law
  intro a ha b hb
  rw [← commutatorElement_eq_one_iff_commute,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (Subgroup.commutator_mem_commutator ha hb)
termination_by Nat.card A
decreasing_by
  have h₁ := subgroup_doubles lt
  have h₂ : 0 < Nat.card (⁅A,A⁆ : Subgroup G) := Nat.card_pos
  omega

omit [Finite G] in
theorem normal_joint (l : List (Probe G)) : (joint l).Normal := by
  induction l with
  | nil => exact Subgroup.normal_top
  | cons u l ih =>
    rw [joint]
    infer_instance

include hs hn desc in
theorem factor_coordinate (l : List (Probe G)) (sol : Group.IsSolvable (joint l)) :
    ∃ u ∈ l, Silent E.linear E.delta u.view.toPerm.ker := by
  have := normal_joint l
  have h := quiet_solvable E hs hn desc (joint l) sol
  clear sol
  induction l with
  | nil =>
    apply False.elim
    apply hn
    exact ⟨0,fun g => by rw [map_zero,sub_zero,h.2 g (Subgroup.mem_top _)]⟩
  | cons u l ih =>
    have := normal_joint l
    rcases detects E hs hn u.view.toPerm.ker (joint l) h with ha | hb
    · exact ⟨u,List.mem_cons_self,quiet_of_kills E desc _ ha⟩
    obtain ⟨v,hv,hk⟩ := ih (normal_joint l) (quiet_of_kills E desc _ hb)
    exact ⟨v,List.mem_cons_of_mem _ hv,hk⟩

end Cut

end Mixed
end GI.LogSquared.Positions
end

