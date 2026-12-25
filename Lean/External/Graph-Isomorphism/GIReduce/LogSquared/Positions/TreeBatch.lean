module

public import GIReduce.LogSquared.Positions.TreeCentral
public import GIReduce.LogSquared.Positions.TreeCandidate

@[expose] public section

/-!
# One entire batch of the initial product, before the separation step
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
variable [Fintype ι] [DecidableEq S] (s : List S) (hs : listGroup s = ⊤)
    (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) {n : ℕ} (b : Basis (Fin n) F V) [DecidableEq F] (x y : V)

variable [Fact p.Prime] [Algebra (ZMod p) F] {e m : ℕ}
    (field : Basis (Fin e) (ZMod p) F) (a : Basis (Fin m) F C)

open Batch
variable (t k : ℕ) (i : FrameIndex D B t k)

abbrev batchTests (q : Success R (initialKernel D f hi B R) x y) :=
  q.tests (batchSection D f hi s hs B R b x field a) (complementMap D f B).ker
    (rowPermutation D f hi B R x t k)

def batchCondition :=
  (initialStep D f hi s hs B R b x y field a).candidate
    (batchSection D f hi s hs B R b x field a) (complementMap D f B).ker
    (rowPermutation D f hi B R x t k)

theorem batch_condition :
    mixedSet R.action C x y ⊆ batchCondition D f hi s hs B R b x y field a t k ∧
    TernaryClosed (batchCondition D f hi s hs B R b x y field a t k) :=
  ⟨Step.necessary _ _ _ _,Step.closed _ _ _ _⟩

def batchReply (next : ∀ q : Success R (initialKernel D f hi B R) x y,
    Stack.Reply (batchTests D f hi s hs B R b x y field a t k q)) :
    Stack.Reply (batchCondition D f hi s hs B R b x y field a t k) := by
  let _ := product_finite D
  let _ := Finite.of_injective f hi
  exact Step.returnRows _ _ _ _ next

end Chart

end Mixed
end GI.LogSquared.Positions
end

