module

public import GIReduce.LogSquared.Positions.TreeBatchRestore

@[expose] public section

/-!
# Run one initial batch, with the original candidate predicate and all scheduled jobs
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
open Blocks.Operators
attribute [local instance] imageEq imageFinite Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable [Finite V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V]

open Coupling
attribute [local instance] indexEq
variable (data : ∀ (q : Success R (initialKernel D f hi B R) x y)
  (i : FrameIndex D B t k) (g : commonGroup D f hi B R x),
  orderedData D f hi s hs B R b x y t k i field a q g)
    (meet : ∀ j : Pair (commonGroup D f hi B R x), j.Reply)

def batchRun : Work (Stack.Reply (batchCondition D f hi s hs B R b x y field a t k)) :=
  letI := product_finite D
  letI := Finite.of_injective f hi
  (initialStep D f hi s hs B R b x y field a).restoreWork
    (batchSection D f hi s hs B R b x field a) (complementMap D f B).ker
    (rowPermutation D f hi B R x t k)
    (fun q => rowFamily D f hi s hs B R b x y t k field a q (data q) meet)

theorem batchRun_trace :
    (batchRun D f hi s hs B R b x y t k field a data meet).Traced
      (Batch.eligible (rootRoster D) B t k) (e*n) (ticketPrice D (e*n)) := by
  let _ := product_finite D
  let _ := Finite.of_injective f hi
  unfold batchRun
  apply Step.restore_trace
  exact fun q => rowFamily_trace D f hi s hs B R b x y t k field a q (data q) meet

theorem batchRun_correct
    (g : ∀ z, (batchRun D f hi s hs B R b x y t k field a data meet).Reply z) :
    let w := batchRun D f hi s hs B R b x y t k field a data meet
    let r := w.plan.run g
    Transport.answers r.answer = batchCondition D f hi s hs B R b x y field a t k ∧
      mixedSet R.action C x y ⊆ Transport.answers r.answer ∧
      BudgetTest.Short r.answer ∧ ∀ j ∈ w.plan.requests g, w.dim j ≤ e*n := by
  intro w r
  exact ⟨r.sound, (batch_condition D f hi s hs B R b x y field a t k).1.trans r.sound.symm.subset,
    r.short, (Work.trace_price _ (batchRun_trace D f hi s hs B R b x y t k field a data meet) g).2⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

