module

public import GITheory.LogSquared.Positions.MovePaired

@[expose] public section

/-!
# Simultaneous movement under classification, with no kernel hypothesis
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open Family

/-- A common bound for the number of generators and the order payment.
The alternating blocks have size six, and the classical packets have
dimension four over the original field. -/
theorem families (main : CFSG) (T : Type) [Group T] [Finite T]
    [IsSimpleGroup T] [Group.IsPerfect T] : Nonempty (Family T cap cap) := by
  rcases main.alternatives T with (h|h|h)|h
  · exact alternating_case h
  · exact Pack.classical_case h
  · exact exceptional_case h
  exact sporadic_case h

/-- Choose the subgroups before the field, dimension and action.
Repeated simple factors are separate coordinates of the surjection. -/
theorem simultaneous (main : CFSG) {J G : Type} [Fintype J] [Group G] [Finite G]
    {T : J → Type} [∀ j, Group (T j)] [∀ j, Finite (T j)] [∀ j, IsSimpleGroup (T j)]
    [∀ j, Group.IsPerfect (T j)] (π : G →* ∀ j, T j) (hp : Surjective π) :
    Simultaneous π cap cap :=
  Family.assemble π (fun j => Classical.choice (families main (T j))) main hp

end Movement

end GI.LogSquared.Positions
end

