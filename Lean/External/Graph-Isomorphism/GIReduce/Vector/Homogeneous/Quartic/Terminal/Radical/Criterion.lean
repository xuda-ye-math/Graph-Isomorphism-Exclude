module

public import GIReduce.Vector.Affine.Search.Derived
public import GIReduce.Position.Batches.Derived
public import GITheory.Group.Services.Radical
public import GITheory.Group.Composition

@[expose] public section

/-!
# Testing solvability in a hidden image

The test computes the terminal derived subgroup on the given permutation
cover, then checks its generators for triviality in the target. It never
needs generators for the kernel of the target homomorphism or a decision
procedure for equality of arbitrary elements of the target.
-/

namespace GI.Vector.Homogeneous.Terminal.Radical

open GI.Service GI.Position.Batches GI.Vector.Affine.Search Subgroup

variable {G L X : Type} [Group G] [Group L] [Fintype X]
    (D : Domain G X) (π : G →* L)

include D in
theorem criterion (U : Subgroup G) :
    terminal U (Fintype.card X * Fintype.card X) ≤ π.ker ↔ Group.IsSolvable (U.map π) := by
  let _ := Finite.of_injective _ D.faithful
  let _ := Finite.of_surjective _ (π.subgroupMap_surjective U)
  have hc := card_le_degree_pow D.ρ D.faithful
  rw [Nat.card_eq_fintype_card (α := X)] at hc
  have hm := (Nat.card_le_card_of_surjective _ (π.subgroupMap_surjective U)).trans
    (U.card_le_card_group.trans hc)
  rw [isSolvable_iff_at_bound hm,← Subgroup.map_derivedSeries_eq (π.subgroupMap_surjective U),
    Subgroup.map_eq_bot_iff,terminal,map_le_iff_le_comap,ker_subgroupMap]
  rfl

variable [DecidableEq X] [DecidableEq G] (test : G → Bool) (ht : ∀ g, test g ↔ π g = 1)

def check (D : Domain G X) (test : G → Bool) (U : Node G (Fintype.card X)) :=
  (terminalList D.ρ U.gens D.points).all test

include ht in
theorem check_iff (U : Node G (Fintype.card X)) :
    check D test U ↔ Group.IsSolvable (U.group.map π) := by
  rw [check,List.all_eq_true,← criterion D π U.group,← U.generated,
    ← terminalList_correct D.ρ U.gens D.points D.faithful D.covers]
  simp only [ht,listGroup,closure_le,Set.subset_def]
  rfl

def soluble (D : Domain G X) (π : G →* L) (test : G → Bool) (ht : ∀ g, test g ↔ π g = 1)
    (U : Node G (Fintype.card X)) : Decidable (Group.IsSolvable (U.group.map π)) :=
  decidable_of_iff _ (check_iff D π test ht U)

end GI.Vector.Homogeneous.Terminal.Radical
