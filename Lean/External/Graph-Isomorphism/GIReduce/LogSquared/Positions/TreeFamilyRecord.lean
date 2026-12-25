module

public import GIReduce.LogSquared.Positions.TreeJoinRecord
public import GIReduce.LogSquared.Positions.TreeRowFamily

@[expose] public section

/-!
# The original frame budget applies to the executed row family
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

def ticketPrice (m₀ : ℕ) (v : FrameTree.Ticket (productNamed D)) :=
  5*m₀^2*2^(∑ j ∈ v.1, 2*(productNamed D).width j)

theorem rowFamily_trace :
    (rowFamily D f hi s hs B R b x y t k field a q data meet).Traced
      (Batch.eligible (rootRoster D) B t k) (e*n) (ticketPrice D (e*n)) := by
  apply Work.traced_join _ _ (Batch.ticket B t k (rowPermutation D f hi B R x t k))
  · intro g
    erw [rowPlan,Schedule.requests]
    exact Batch.issued _ _ _ _ _ _ rfl
  · exact fun j => pairWork_price D f hi s hs B R b x y t k j.1 field a q j.2 (data j.1 j.2)

end Chart

end Mixed
end GI.LogSquared.Positions
end

