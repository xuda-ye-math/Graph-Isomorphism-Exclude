module

public import GIReduce.LogSquared.Positions.TreeRows
public import GIReduce.LogSquared.Positions.TreeAdaptive

@[expose] public section

/-!
# The complementary image of an actual row stabilizer and every later subgroup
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

abbrev rowLabels := (rowPermutation D f hi B R x t k).stabilizer i

def rowInclusion :=
  (commonGroup D f hi B R x).subtype.comp (rowLabels D f hi B R x t k i).subtype

abbrev rowProjection :=
  projection (rowPermutation D f hi B R x t k) i (complementMap D f B)

abbrev rowImage := (rowProjection D f hi B R x t k i).range

def rowKernel := Batch.residual (initialKernel D f hi B R)
  (rowInclusion D f hi B R x t k i) (rowProjection D f hi B R x t k i).rangeRestrict

instance rowKernel_normal : (rowKernel D f hi B R x t k i).Normal :=
  residual_normal _ _ _ (rowProjection D f hi B R x t k i).rangeRestrict_surjective

theorem image_bounds (L : Subgroup (rowImage D f hi B R x t k i)) :
    Nat.card (L ⧸ (rowKernel D f hi B R x t k i).subgroupOf L) ≤
        2^(2 * ∑ j ∈ B, activeBits D j) ∧
    Periods (L ⧸ (rowKernel D f hi B R x t k i).subgroupOf L)
      (2^(2 * ∑ j ∈ B, (productNamed D).width j)) := by
  let _ := product_finite D
  let _ := Finite.of_injective f hi
  let _ := Finite.of_surjective _ (rowProjection D f hi B R x t k i).rangeRestrict_surjective
  obtain ⟨ho,hp⟩ := label_bounds D f hi R.action B
  obtain ⟨ha,hb⟩ := adaptive_bounds (initialKernel D f hi B R) (rowInclusion D f hi B R x t k i)
    _ (rowProjection D f hi B R x t k i).rangeRestrict_surjective hp L
  exact ⟨ha.trans ho,hb⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

