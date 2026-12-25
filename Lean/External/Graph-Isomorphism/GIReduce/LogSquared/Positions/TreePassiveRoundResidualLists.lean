module

public import GIReduce.LogSquared.Positions.TreePassiveRoundBracketList

@[expose] public section

/-!
# Equality by sifting the joint defect and short generators of each central extension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open Function Subgroup GI.Vector.Source GI.Service GI.LogSquared.Models
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {B I X : Type} [Group B] {T : I → Type} [∀ i, Group (T i)]
    [Fintype I] [DecidableEq I] [∀ i, DecidableEq (T i)]
    [Fintype X] [DecidableEq X] [DecidableEq B]
    (π : B →* ∀ i, T i) (D : Domain B X) (s : List B) (hs : listGroup s = ⊤)
    (tabs : ∀ i, CoverTable (T i))

local notation "depthX" => Fintype.card X^2
attribute [local instance] jointDefect_normal

def residualEqual : DecidableEq (residual π depthX) :=
  let _ : DecidablePred (· ∈ jointDefect π depthX) := fun g =>
    decidable_of_iff (Sift.fastMember D.ρ D.points (defectList π D s hs tabs) g = true)
      (by rw [Sift.fastMember_correct D.ρ D.faithful D.points D.covers,defectList_eq])
  inferInstanceAs (DecidableEq (B ⧸ jointDefect π depthX))

def liftSeeds (i : I) : List (liftImage π depthX i) :=
  asMembers (liftImage π depthX i)
    ((axisList π D s hs tabs i).map (reduceAxes π depthX))
    (by rw [listGroup_map,axisList_eq]; rfl)

theorem liftSeeds_top (i : I) : listGroup (liftSeeds π D s hs tabs i) = ⊤ :=
  asMembers_generated _ _ _

theorem liftSeeds_size (i : I) : (liftSeeds π D s hs tabs i).length ≤ depthX := by
  rw [liftSeeds,asMembers,List.length_map,List.length_attach,List.length_map]
  exact axisList_size π D s hs tabs i

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (T i)] [DecidableEq B] [DecidableEq X] in
include D in
theorem degree_depth : Nat.card B ≤ 2^depthX := by
  rw [pow_two,← Nat.card_eq_fintype_card]
  exact card_le_degree_pow D.ρ D.faithful

end Passive

end Mixed
end GI.LogSquared.Positions
end

