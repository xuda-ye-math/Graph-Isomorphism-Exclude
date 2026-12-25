module

public import GIReduce.LogSquared.Positions.TreeRowCharge
public import GIReduce.LogSquared.Positions.BlockValid

@[expose] public section

/-!
# Recording actual layer dimensions on the complementary image of an initial row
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

open GI.LogSquared.Positions.Mixed.Blocks

theorem record_row {m n : ℕ} {Z A' k₀ : Type} [Ring A'] [AddCommGroup Z]
    [Module A' Z] [Field k₀] [Algebra k₀ A'] [Module k₀ Z] [IsScalarTower k₀ A' Z]
    [FiniteDimensional k₀ Z] (d : Fin n → Grade F (rowKernel D f hi B R x t k i))
    (hz : finrank k₀ Z ≤ m) (hd : ∀ j, (d j).dim = gradeDim A' Z k₀ j.val)
    (hf : ∀ j, (d j).Fits m)
    {children : List ℕ} (he : children.Sublist ((List.ofFn d).flatMap Grade.budget)) :
    Recorded m (∑ j ∈ B, 2*(productNamed D).width j) children := by
  rw [← Finset.mul_sum]
  exact Recorded.layers d (fun L => (image_bounds D f hi B R x t k i L).2) hz hd hf he

end Chart

end Mixed
end GI.LogSquared.Positions
end

