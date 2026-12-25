module

public import GIReduce.LogSquared.Positions.ChartBranches

@[expose] public section

/-!
# Generate the actual complementary subgroup from the cut stabilizer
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

variable {r : ℕ} (B J : Short A w u r)

variable (s : List S) (hs : listGroup s = ⊤) [Finite S]

def cutList : List (stabilizer D η B) :=
  let χ := watch D η B
  smallGenerators χ.ker (fun g => decide (χ g = 1))
    (fun _ => by rw [decide_eq_true_eq,MonoidHom.mem_ker])
    (stabRows s (permute D η r) B) (48^(region B.val).card)

include hs in
theorem cutList_spec :
    listGroup (cutList D η B s) = (watch D η B).ker ∧
    (cutList D η B s).length ≤ 48^(region B.val).card *
      (2*(Fintype.card (Short A w u r)*(2*s.length))) := by
  let χ := watch D η B
  have he := smallGenerators_spec χ.ker (fun g => decide (χ g = 1))
    (fun _ => by rw [decide_eq_true_eq,MonoidHom.mem_ker]) _ _
    (stabRows_generated s (permute D η r) B hs) (cut_bound D η B)
  exact ⟨he.1,he.2.trans (Nat.mul_le_mul_left _
    (Nat.mul_le_mul_left _ (stabRows_length _ _ _)))⟩

def projectedList : List (remainder D η B) :=
  (internalGenerators _ _ (cutList_spec D η B s hs).1).map (projected D η B).rangeRestrict

theorem projected_top : listGroup (projectedList D η B s hs) = ⊤ := by
  rw [projectedList,listGroup_map,internalGenerators_top,
    Subgroup.map_top_of_surjective _ (MonoidHom.rangeRestrict_surjective _)]

theorem projected_count (hu : Fintype.card X ≤ u) :
    (projectedList D η B s hs).length ≤ 48^u * (2*(2^u*(2*s.length))) := by
  rw [projectedList,List.length_map,internalGenerators,List.length_pmap]
  exact (cutList_spec D η B s hs).2.trans
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ((Finset.card_le_univ _).trans hu))
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (short_count r hu))))

end Chart

end Mixed
end GI.LogSquared.Positions
end

