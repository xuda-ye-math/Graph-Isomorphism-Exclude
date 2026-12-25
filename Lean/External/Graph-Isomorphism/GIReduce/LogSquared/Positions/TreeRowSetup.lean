module

public import GIReduce.LogSquared.Positions.TreeRowLift

@[expose] public section

/-!
# Only grade coordinates and pair intersections remain as inputs to the row factory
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
variable [Fintype ι] [DecidableEq S] (s : List S) (hs : listGroup s = ⊤)
    (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F] (x y : V)

open Batch
variable (t k : ℕ) (i : FrameIndex D B t k)
variable (q : Success R (initialKernel D f hi B R) x y)

open Blocks.Sections
attribute [local instance] imageEq imageFinite
variable {L Z K : Type} [Ring L] [AddCommGroup Z] [Module L Z] [Field K] [Algebra K L]
    [Module K Z] [IsScalarTower K L Z] [FiniteDimensional K Z]
    (U : Blocks.Sections.Cover L K (rowImage D f hi B R x t k i) Z) (v w : Z)

structure RowSetup where
  grade : ∀ z : U.Ticket v w,
    Required (rowKernel D f hi B R x t k i) (imageDomain D f hi B R x t k i)
      _ (rowResidual_eq D f hi s hs B R b x t k i) z.coset z.input (batchCap D B)
  meet : ∀ (z : U.Ticket v w) (a : Coupling.Pair (Tail.group z.coset)), a.Reply

def rowFactory (data : RowSetup D f hi s hs B R b x t k i U v w) :
    U.Factory v w (rowPeriod D B) :=
  U.build v w (rowKernel D f hi B R x t k i) (imageDomain D f hi B R x t k i)
    _ (rowResidual_eq D f hi s hs B R b x t k i) _ (imageListAt_top D f hi B R x y t k i q)
    (rowBounds D f hi B R x t k i) data.grade data.meet

end Chart

end Mixed
end GI.LogSquared.Positions
end

