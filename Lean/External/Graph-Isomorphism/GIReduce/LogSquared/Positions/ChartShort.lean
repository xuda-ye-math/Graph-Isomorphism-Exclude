module

public import GIReduce.LogSquared.Positions.ChartPull

@[expose] public section

/-!
# The bounded light batches carry the actual restricted permutation action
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

abbrev Short (A : Layout G X ι) (w : ι → ℕ) (u r : ℕ) :=
  {B : Finset (Light A w u) // B.card ≤ limit r (level u)}

variable (r : ℕ)

def permute : RightAction S (Short A w u r) where
  act B g := ⟨(subsets (light D η)).act B.val g,by
    rw [subsets,Finset.card_map]
    exact B.property⟩
  act_one B := Subtype.ext ((subsets (light D η)).act_one B.val)
  act_mul B g h := Subtype.ext ((subsets (light D η)).act_mul B.val g h)

theorem move_region (B : Short A w u r) (g : S) :
    (subsets D.lifted.action).act (region B.val) (η g) =
      region ((permute D η r).act B g).val := by
  ext x
  rw [subsets_mem,region,region,Finset.mem_filter,Finset.mem_filter]
  simp only [Finset.mem_univ,true_and]
  change (∀ h : w (A.color ((η g).val.outer x)) < Nat.clog 2 (u+2), _) ↔ _
  constructor
  · intro h hx
    exact (subsets_mem (light D η) B.val g ⟨x,hx⟩).mpr
      (h (by rw [color D η]; exact hx))
  intro h hx
  have he : w (A.color x) < Nat.clog 2 (u+2) := by rwa [color D η] at hx
  exact (subsets_mem (light D η) B.val g ⟨x,he⟩).mp (h he)

omit [DecidableEq X] in
theorem short_count (hu : Fintype.card X ≤ u) :
    Fintype.card (Short A w u r) ≤ 2^u := by
  refine (Fintype.card_subtype_le _).trans ?_
  rw [Fintype.card_finset]
  exact Nat.pow_le_pow_right (by decide) (card_light hu)

end Chart

end Mixed
end GI.LogSquared.Positions
end

