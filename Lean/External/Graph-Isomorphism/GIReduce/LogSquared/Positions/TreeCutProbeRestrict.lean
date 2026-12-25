module

public import GIReduce.LogSquared.Positions.TreeCutPeel

@[expose] public section

/-!
# The same list of projections works in every subgroup of the original product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Cut
open Module GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.Service GI.LogSquared.Classical.Natural
variable {G K : Type} [Group G] [Group K] (j : G →* K) (hj : Function.Injective j)

theorem pulled_view (u : Probe K) :
    (u.view.comap j).toPerm = u.view.toPerm.comp j := by
  ext g y
  simp

def pullProbe (u : Probe K) : Probe G where
  Y := u.Y
  view := u.view.comap j
  cap := u.cap
  small := by
    apply le_trans _ u.small
    rw [pulled_view,Subgroup.index_ker,Subgroup.index_ker]
    have h : (u.view.toPerm.comp j).range ≤ u.view.toPerm.range := by
      rintro _ ⟨g,rfl⟩
      exact ⟨j g,rfl⟩
    exact Nat.card_le_card_of_injective _ (Subgroup.inclusion_injective h)

theorem joint_comap (l : List (Probe K)) :
    joint (l.map (pullProbe j)) = (joint l).comap j := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    rw [List.map_cons,joint,joint,ih,Subgroup.comap_inf]
    congr 1
    change (u.view.comap j).toPerm.ker = _
    rw [pulled_view]
    rfl

include hj in
theorem joint_subgroup (l : List (Probe K)) (h : Group.IsSolvable (joint l)) :
    Group.IsSolvable (joint (l.map (pullProbe j))) := by
  rw [joint_comap]
  exact Group.isSolvable_of_isSolvable_injective (j.subgroupComap_injective _ hj)

def faithfulDomain {P : Type} (D : Domain K P) : Domain G P where
  ρ := D.ρ.comap j
  faithful := by
    intro a b h
    apply hj
    apply D.faithful
    ext y
    have he := DFunLike.congr_fun h y
    simpa using he
  points := D.points
  covers := D.covers
  nodup := D.nodup

end Cut

end Mixed
end GI.LogSquared.Positions
end

