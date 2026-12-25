module

public import GIReduce.LogSquared.Positions.TreeRowTrace

@[expose] public section

/-!
# Run the ordered comparison and lift its answer without changing the recursive trace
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

def imageWork : Work (Stack.Reply (pairLabels (batchSection D f hi s hs B R b x field a)
    (complementMap D f B).ker (rowPermutation D f hi B R x t k) i (complementMap D f B) rfl
    (outsideSource R (initialKernel D f hi B R) x) q.inside r₀)) :=
  let Z := orderedInput D f hi s hs B R b x y t k i field a q r₀ data
  ⟨Z.Job,Z.Answer,Z.dim,runRow D f hi s hs B R b x y t k i field a q r₀ data⟩

theorem imageWork_price :
    (imageWork D f hi s hs B R b x y t k i field a q r₀ data).Priced (e*n)
      (5*(e*n)^2*2^(∑ j ∈ B, 2*(productNamed D).width j)) :=
  fun g => runRow_price D f hi s hs B R b x y t k i field a q r₀ data g

def pairWork : Work (Schedule.Answer (W := rowPermutation D f hi B R x t k)
      (rowPredicate D f hi s hs B R b x y t k field a q) (i,r₀)) := by
  let _ := product_finite D
  let _ := Finite.of_injective f hi
  refine (imageWork D f hi s hs B R b x y t k i field a q r₀ data).map fun r => ?_
  let a := pullRow D f hi B R x y t k i q r
  apply shiftRow _ _ _ r₀
  refine ⟨a.answer,a.sound.trans ?_,a.short⟩
  ext g
  exact pair_iff _ _ _ _ _ _ _ _ _ g

theorem pairWork_price :
    (pairWork D f hi s hs B R b x y t k i field a q r₀ data).Priced (e*n)
      (5*(e*n)^2*2^(∑ j ∈ B, 2*(productNamed D).width j)) := by
  unfold pairWork
  exact Work.map_priced _ _ (imageWork_price D f hi s hs B R b x y t k i field a q r₀ data)

end Chart

end Mixed
end GI.LogSquared.Positions
end

