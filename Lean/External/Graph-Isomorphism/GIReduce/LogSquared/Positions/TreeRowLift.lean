module

public import GIReduce.LogSquared.Positions.TreeRowList

@[expose] public section

/-!
# Sift a preimage along the complementary projection on the actual row generators
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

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
variable 
    (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x y : V)

open Batch
variable (t k : ℕ) (i : FrameIndex D B t k)

variable [Fintype ι]
variable (q : Success R (initialKernel D f hi B R) x y)

def rowLift := (rowDomain D f hi B R x t k i).lift
  (imageDomain D f hi B R x t k i) (rowProjection D f hi B R x t k i).rangeRestrict
  (rowListAt D f hi B R x y t k i q)

theorem rowLift_ok : Function.RightInverse (rowLift D f hi B R x y t k i q)
    (rowProjection D f hi B R x t k i).rangeRestrict :=
  GI.Service.Domain.lift_eq _ _ _ _ (rowListAt_top D f hi B R x y t k i q)
    (rowProjection D f hi B R x t k i).rangeRestrict_surjective

abbrev imageEq : DecidableEq (rowImage D f hi B R x t k i) :=
  ((pad_injective D B).comp (rowImage D f hi B R x t k i).subtype_injective).decidableEq

abbrev imageFinite : Finite (rowImage D f hi B R x t k i) := by
  let _ := product_finite D
  exact Finite.of_injective _ ((pad_injective D B).comp
    (rowImage D f hi B R x t k i).subtype_injective)

end Chart

end Mixed
end GI.LogSquared.Positions
end

