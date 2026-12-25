module

public import GIReduce.LogSquared.Positions.TreeRowSetup
public import GIReduce.LogSquared.Positions.BlockRowProgram
public import GIReduce.LogSquared.Positions.TreeBatch

@[expose] public section

/-!
# Specialize to the coefficient ring and the actual shifted target of each ordered pair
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

variable [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)
variable (q : Success R (initialKernel D f hi B R) x y)
variable (r₀ : commonGroup D f hi B R x)
open Blocks.Operators
attribute [local instance] imageEq imageFinite Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable [Finite V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]

abbrev actionAt := rowCover (batchSection D f hi s hs B R b x field a)
  (complementMap D f B).ker (rowPermutation D f hi B R x t k) i (complementMap D f B)
  rfl (rowLift D f hi B R x y t k i q) (rowLift_ok D f hi B R x y t k i q) (ZMod p)

abbrev orderedData := RowSetup D f hi s hs B R b x t k i
  (actionAt D f hi s hs B R b x y t k i field a q) (outsideSource R (initialKernel D f hi B R) x)
  (((batchSection D f hi s hs B R b x field a).lift r₀⁻¹).val.unop q.inside)

def orderedInput (data : orderedData D f hi s hs B R b x y t k i field a q r₀) :
    Blocks.Operators.Input (batchSection D f hi s hs B R b x field a)
  (complementMap D f B).ker (rowPermutation D f hi B R x t k) i (complementMap D f B)
  rfl (rowLift D f hi B R x y t k i q) (rowLift_ok D f hi B R x y t k i q) (ZMod p)
      (outsideSource R (initialKernel D f hi B R) x) q.inside r₀ (rowPeriod D B) :=
  rowFactory D f hi s hs B R b x y t k i q _ _ _ data

end Chart

end Mixed
end GI.LogSquared.Positions
end

