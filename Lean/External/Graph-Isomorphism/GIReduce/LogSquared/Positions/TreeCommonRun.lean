module

public import GIReduce.LogSquared.Positions.TreeAcross

@[expose] public section

/-!
# Run all prescribed batches and recover their complete common coset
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
    (J : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F] (x y : V)

open Batch
variable (r₁ t k : ℕ)

variable [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)
open Blocks.Operators
attribute [local instance] imageEq imageFinite Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable [Finite V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]

open Coupling
attribute [local instance] indexEq
variable (data : ∀ (B : Finset (Heavy A w u)) (q : Success R (initialKernel D f hi B R) x y)
  (i : FrameIndex D B t k) (g : commonGroup D f hi B R x),
  orderedData D f hi s hs B R b x y t k i field a q g)
    (meet : ∀ (B : Finset (Heavy A w u)) (j : Pair (commonGroup D f hi B R x)), j.Reply)
    (joint : ∀ j : Pair S, j.Reply)

abbrev nodeBatches := FrameTree.batches (activeBits D) J (rootCut D r₁ t) t

abbrev predicateAt (B : Finset (Heavy A w u)) :=
  batchCondition D f hi s hs B R b x y field a t k

def commonTest := Across.condition (predicateAt D f hi s hs R b x y t k field a)
  (nodeBatches D J r₁ t)

def commonRun : Work (Stack.Reply (commonTest D f hi s hs J R b x y r₁ t k field a)) :=
  Work.join
    (fun B => batchRun D f hi s hs B R b x y t k field a (data B) (meet B))
    (Across.execute (predicateAt D f hi s hs R b x y t k field a)
      (nodeBatches D J r₁ t) s hs joint (labelDomain D f hi))

omit [Fintype ι] [Fact p.Prime] in
theorem treePairs_eq :
    treePairs D J r₁ t k = (nodeBatches D J r₁ t).flatMap
      (fun B => Batch.eligible (rootRoster D) B t k) := by
  exact List.filter_flatMap (l := nodeBatches D J r₁ t)
    (g := fun B => (((rootRoster D).rows t k) ×ˢ (rootRoster D).rows t k).map (Prod.mk B))
    (f := fun z => decide (FrameTree.tags (A := productNamed D) z.2.1 ∪
      FrameTree.tags (A := productNamed D) z.2.2 ⊆ z.1))

theorem commonRun_trace :
    (commonRun D f hi s hs J R b x y r₁ t k field a data meet joint).Traced
      (treePairs D J r₁ t k) (e*n) (ticketPrice D (e*n)) := by
  rw [treePairs_eq]
  apply Work.traced_list _ _ _ _ _ _ _ (Across.requests _ _ _ _ _ _)
  exact fun B => batchRun_trace D f hi s hs B R b x y t k field a (data B) (meet B)

end Chart

end Mixed
end GI.LogSquared.Positions
end

