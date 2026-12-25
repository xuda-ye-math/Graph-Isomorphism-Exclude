module

public import GIReduce.LogSquared.Positions.ChartCalls
public import GIReduce.Position.Budget.Outer

@[expose] public section

/-!
# The actual generator list inside the heavy-name stabilizer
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

variable [Finite S] (s : List S) (hs : listGroup s = ⊤) (hu : Fintype.card X ≤ u)

include hs hu in
theorem name_member (g : S) (hg : g ∈ nameGenerators D η s) :
    g ∈ naming D η := by
  rw [← (name_output D η s hs hu).1.generated]
  exact Subgroup.subset_closure hg

def initial (hs : listGroup s = ⊤) (hu : Fintype.card X ≤ u) : List (naming D η) :=
  (nameGenerators D η s).pmap (fun g hg => ⟨g,hg⟩) (name_member D η s hs hu)

theorem initial_generated : listGroup (initial D η s hs hu) = ⊤ := by
  apply Subgroup.map_injective (naming D η).subtype_injective
  rw [← listGroup_map,Subgroup.map_top,Subgroup.subtype_range]
  have he : (initial D η s hs hu).map (naming D η).subtype = nameGenerators D η s := by
    simp [initial,List.map_pmap]
  rw [he]
  exact (name_output D η s hs hu).1.generated

theorem initial_bound :
    (initial D η s hs hu).length ≤ 2^(LinearLayout.mass A w) * (2*s.length) := by
  rw [initial,List.length_pmap]
  exact (name_output D η s hs hu).2.2

end Chart

end Mixed
end GI.LogSquared.Positions
end

