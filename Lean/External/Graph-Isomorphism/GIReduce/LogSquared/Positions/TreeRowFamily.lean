module

public import GIReduce.LogSquared.Positions.TreePairWork

@[expose] public section

/-!
# All row constraints on a successful preliminary match with the common coset restored later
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
open Blocks.Operators
attribute [local instance] imageEq imageFinite Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable [Finite V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]

open Coupling
attribute [local instance] indexEq
variable (data : ∀ (i : FrameIndex D B t k) (g : commonGroup D f hi B R x),
  orderedData D f hi s hs B R b x y t k i field a q g)
    (meet : ∀ j : Pair (commonGroup D f hi B R x), j.Reply)

def allPairs (j : FrameIndex D B t k × commonGroup D f hi B R x) :
    Work (Schedule.Answer (W := rowPermutation D f hi B R x t k)
      (rowPredicate D f hi s hs B R b x y t k field a q) j) :=
  pairWork D f hi s hs B R b x y t k j.1 field a q j.2 (data j.1 j.2)

def rowPlan := (rowSchedule D f hi s hs B R b x y t k q).gatherRows
  (rowPredicate D f hi s hs B R b x y t k field a q) meet
  ((labelDomain D f hi).restrict (commonGroup D f hi B R x))
  (rowSet_closed _ _ _ _ _)

def rowFamily :
    Work (Stack.Reply (batchTests D f hi s hs B R b x y field a t k q)) :=
  Work.join (allPairs D f hi s hs B R b x y t k field a q data)
    (rowPlan D f hi s hs B R b x y t k field a q meet)

theorem rowFamily_price :
    (rowFamily D f hi s hs B R b x y t k field a q data meet).Priced (e*n)
      (((rootRoster D).rows t k).length^2 * (5*(e*n)^2*2^(∑ j ∈ B, 2*(productNamed D).width j))) := by
  apply Work.join_price
  · exact fun j => pairWork_price D f hi s hs B R b x y t k j.1 field a q j.2 (data j.1 j.2)
  · intro g
    erw [rowPlan,Schedule.requests]
    exact (schedule_limits D f hi s hs B R b x y t k q).1

end Chart

end Mixed
end GI.LogSquared.Positions
end

