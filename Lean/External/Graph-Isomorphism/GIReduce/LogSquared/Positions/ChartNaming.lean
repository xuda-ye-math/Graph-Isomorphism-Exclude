module

public import GIReduce.LogSquared.Positions.ChartNames

@[expose] public section

/-!
# Compute the naming cosets and the full pointwise stabilizer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.LogSquared.Coordinates GI.Vector.Coordinates GI.FiniteAlgebra Module
open GI.Position.Batches.Mixed
variable {G X ι : Type} [Group G] [Fintype X] [DecidableEq ι]
    {A : Layout G X ι} {w : ι → ℕ} {u p : ℕ} (D : Atlas A w u p)

namespace Chart
variable [DecidableEq X] {S : Type} [Group S] (η : S →* D.lifted.ambient)

variable (fixedNames : ∀ g, ∀ x : Heavy A w u, (η g).val.outer x.val = x.val)

def nameTest (g : S) : Bool :=
  decide (∀ i : Heavy A w u, (η g).val.outer i.val = i.val)

theorem nameTest_iff (g : S) : nameTest D η g = true ↔ g ∈ naming D η := by
  rw [nameTest,decide_eq_true_eq,show g ∈ naming D η ↔ η g ∈ Main D from Iff.rfl,
    Main,Subgroup.mem_iInf]
  rfl

variable (s : List S)

def nameReps := tails (naming D η) (nameTest D η) (nameTest_iff D η) s
  (2^(LinearLayout.mass A w))
def nameGenerators := smallGenerators (naming D η) (nameTest D η) (nameTest_iff D η) s
  (2^(LinearLayout.mass A w))

theorem name_output [Finite S] (hs : listGroup s = ⊤) (hu : Fintype.card X ≤ u) :
    RightCosets.Output (naming D η) (nameReps D η s) (nameGenerators D η s) ∧
      (nameReps D η s).length ≤ 2^(LinearLayout.mass A w) ∧
      (nameGenerators D η s).length ≤ 2^(LinearLayout.mass A w) * (2*s.length) := by
  have hi := name_bound D η hu
  exact ⟨RightCosets.output _ _ _ s _ hs hi,(tails_spec _ _ _ s _ hs hi).1,
    (smallGenerators_spec _ _ _ s _ hs hi).2⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

