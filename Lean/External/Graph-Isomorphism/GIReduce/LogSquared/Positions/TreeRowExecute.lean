module

public import GIReduce.LogSquared.Positions.TreeRowData

@[expose] public section

/-!
# Read an ordered label answer back as the original test on each element of the row stabilizer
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
variable (data : orderedData D f hi s hs B R b x y t k i field a q r₀)

def runRow := Blocks.Operators.program (batchSection D f hi s hs B R b x field a)
  (complementMap D f B).ker (rowPermutation D f hi B R x t k) i (complementMap D f B)
  rfl (rowLift D f hi B R x y t k i q) (rowLift_ok D f hi B R x y t k i q) (ZMod p)
  (outsideSource R (initialKernel D f hi B R) x) q.inside r₀
  (orderedInput D f hi s hs B R b x y t k i field a q r₀ data)

variable (service : ∀ z, (orderedInput D f hi s hs B R b x y t k i field a q r₀ data).Answer z)

theorem runRow_iff (g : rowLabels D f hi B R x t k i) :
    (rowProjection D f hi B R x t k i).rangeRestrict g ∈
      Transport.answers ((runRow D f hi s hs B R b x y t k i field a q r₀ data).run service).answer ↔
    rowTest (batchSection D f hi s hs B R b x field a) (complementMap D f B).ker
      (rowPermutation D f hi B R x t k) (outsideSource R (initialKernel D f hi B R) x)
      q.inside (g.val*r₀) i := by
  rw [((runRow D f hi s hs B R b x y t k i field a q r₀ data).run service).sound]
  exact pair_iff _ _ _ _ _ _ _ _ _ g

def rowDims := ((runRow D f hi s hs B R b x y t k i field a q r₀ data).requests service).map
  (orderedInput D f hi s hs B R b x y t k i field a q r₀ data).dim

theorem runRow_price :
    let ds := rowDims D f hi s hs B R b x y t k i field a q r₀ data service
    FrameTree.Levels.squares ds ≤
      5*(e*n)^2*2^(∑ j ∈ B, 2*(productNamed D).width j) ∧ ∀ d ∈ ds, d ≤ e*n := by
  apply program_price (batchSection D f hi s hs B R b x field a)
    (complementMap D f B).ker (rowPermutation D f hi B R x t k) i (complementMap D f B)
    rfl (rowLift D f hi B R x y t k i q) (rowLift_ok D f hi B R x y t k i q) (ZMod p)
    (outsideSource R (initialKernel D f hi B R) x) q.inside r₀
    (orderedInput D f hi s hs B R b x y t k i field a q r₀ data) service
  · let _ := Module.Finite.of_basis field
    have hdim := (initialSpace D f hi B R x).finrank_le
    rw [← Module.finrank_mul_finrank (ZMod p) F (initialSpace D f hi B R x),
      finrank_eq_card_basis field,Fintype.card_fin]
    rw [finrank_eq_card_basis b,Fintype.card_fin] at hdim
    exact Nat.mul_le_mul_left _ hdim
  · rw [rowPeriod,Finset.mul_sum]

end Chart

end Mixed
end GI.LogSquared.Positions
end

