module

public import GIReduce.LogSquared.Positions.BlockGrades

@[expose] public section

/-!
# The batch estimate for any executed sublist of the semisimple and affine calls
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

attribute [local instance] Atlas.rightModule Atlas.rightTower pointType

attribute [local instance] ambientEq

variable [DecidableEq X] {r : ℕ} (h : LinearLayout A w u r p)

open Discrepancy
variable {S : Type} [Group S] (f : S →* HeavyProduct D) (hi : Function.Injective f)

attribute [local instance] productEq
variable (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x y : V) (t k : ℕ)

open Batch

variable (i : FrameIndex D B t k)

open GI.LogSquared.Positions.Mixed.Blocks FrameTree.Levels

theorem row_charge {m : ℕ} (ds : List (Grade F (rowKernel D f hi B R x t k i)))
    (hf : ∀ d ∈ ds, d.Fits m) (hm : (ds.map Grade.dim).sum ≤ m)
    {children : List ℕ} (he : children.Sublist (ds.flatMap Grade.budget)) :
    squares children ≤ 5*m^2 * 2^(∑ j ∈ B, 2*(productNamed D).width j) ∧
      ∀ n ∈ children, n ≤ m := by
  have hb := fun L => (image_bounds D f hi B R x t k i L).2
  obtain ⟨hs,hn⟩ := all_grades hb ds hf hm
  refine ⟨((he.map _).sum_le_sum (fun _ _ => Nat.zero_le _)).trans (hs.trans ?_),
    fun n h => hn n (he.subset h)⟩
  rw [← Finset.mul_sum]
  have hp : 1 ≤ 2^(2 * ∑ j ∈ B, (productNamed D).width j) := Nat.one_le_two_pow
  calc
    _ ≤ (5 * 2^(2 * ∑ j ∈ B, (productNamed D).width j)) * m^2 :=
      Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring

end Chart

end Mixed
end GI.LogSquared.Positions
end

