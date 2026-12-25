module

public import GIReduce.LogSquared.Positions.ChartShort

@[expose] public section

/-!
# Compatible batch table with an arbitrary fixed right shift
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

variable {F V C : Type} [Field F] [AddCommGroup V] [Module F V]
    [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F D.lifted.ambient V C) {r : ℕ}

variable (x y : V) (E : Choices D R x) (z : D.lifted.ambient) (r : ℕ)

def grid : Table S (Short A w u r) :=
  fun B J => {g | (permute D η r).act B g = J ∧
    R.entry (algebra D R x E r B.val) (source D R x B.val)
      (span D R y ((subsets D.lifted.action).act (region J.val) z)) y (η g * z)}

theorem matches_iff :
    Matches (permute D η r) (grid D η R x y E z r) =
      {g | η g * z ∈ relaxed D R x y E r} := by
  ext g
  constructor
  · intro h B hb
    rw [RightAction.act_mul,move_region D η r ⟨B,hb⟩]
    exact (h ⟨B,hb⟩).2
  intro h B
  have he := h B.val B.property
  rw [RightAction.act_mul,move_region D η r B] at he
  exact ⟨rfl,he⟩

include fixedNames in
theorem compatible : Compatible (permute D η r) (grid D η R x y E z r) where
  moves _ _ _ h := h.1
  ternary B I J K g h k hg hh hk := by
    refine ⟨(permute D η r).act_ternary hg.1 hh.1 hk.1,?_⟩
    have ht (a : S) : η a ∈ Main D := Subgroup.mem_iInf.mpr (fixedNames a)
    have he : η g * z * (η h * z)⁻¹ = η g * (η h)⁻¹ := by
      rw [mul_inv_rev,← mul_assoc,mul_inv_cancel_right]
    have hu : η g * z * (η h * z)⁻¹ ∈ Main D := by
      rw [he]
      exact (Main D).mul_mem (ht g) ((Main D).inv_mem (ht h))
    have hz : (subsets D.lifted.action).act (region B.val) (η g * z * (η h * z)⁻¹) =
        region I.val := by
      rw [he,RightAction.act_mul,move_region D η r B,hg.1,← hh.1,← move_region D η r I,
        RightAction.act_inv]
    have hm : η (g*h⁻¹*k) * z = η g * z * (η h * z)⁻¹ * (η k * z) := by
      rw [he,map_mul,map_mul,map_inv,mul_assoc (η g * (η h)⁻¹)]
    rw [hm]
    exact R.entry_ternary hg.2 hh.2 hk.2 (fun _ hc _ ha => pull_algebra D R hu hz x E hc ha)

end Chart

end Mixed
end GI.LogSquared.Positions
end

