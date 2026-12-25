module

public import GIReduce.LogSquared.Positions.TreeCommonTails
public import GIReduce.LogSquared.Positions.TreeRowUnion

@[expose] public section

/-!
# Install the common kernel and all admitted rows in the ordered schedule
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
attribute [local instance] indexEq
include q in

def rowSchedule : Batch.Schedule (rowPermutation D f hi B R x t k) where
  rows := indexList (rootRoster D) B t k
  all := index_mem _ _ _ _
  gens := silentGens D f hi s hs B R b x
  reps := silentTails D f hi s hs B R b x y q
  covers := by rw [silentGens_eq]; exact (silentTails_spec D f hi s hs B R b x y q).2
  fixed := by
    rw [silentGens_eq]
    exact fun g hg j => kernel_fixes D f hi B R x t k g hg j

theorem schedule_limits :
    let L := rowSchedule D f hi s hs B R b x y t k q
    L.asks.length ≤ ((rootRoster D).rows t k).length ^ 2 ∧ L.reps.length ≤ batchCap D B := by
  intro L
  exact ⟨L.asks_count.trans (Nat.pow_le_pow_left (index_length (rootRoster D) B t k) 2),
    (silentTails_spec D f hi s hs B R b x y q).1⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

