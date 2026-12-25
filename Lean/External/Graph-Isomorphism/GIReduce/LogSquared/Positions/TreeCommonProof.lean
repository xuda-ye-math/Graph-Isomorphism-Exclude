module

public import GIReduce.LogSquared.Positions.TreeSourceAlgebra

@[expose] public section

/-!
# At the initial product every common solution satisfies the scheduled rows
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

open GI.FiniteAlgebra.Transport

omit [Finite V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V] in
theorem common_necessary :
    mixedSet R.action C x y ⊆ commonTest D f hi s hs J R b x y r₁ t k field a :=
  fun _ hg B _ => (batch_condition D f hi s hs B R b x y field a t k).1 hg

theorem commonRun_correct (g : ∀ z, (commonRun D f hi s hs J R b x y r₁ t k field a data meet joint).Reply z) :
    let w := commonRun D f hi s hs J R b x y r₁ t k field a data meet joint
    let r := w.plan.run g
    answers r.answer = commonTest D f hi s hs J R b x y r₁ t k field a ∧
    mixedSet R.action C x y ⊆ answers r.answer ∧ BudgetTest.Short r.answer ∧
    FrameTree.Levels.squares (w.dims g) ≤
      ((treePairs D J r₁ t k).map (ticketPrice D (e*n))).sum ∧
    ∀ j ∈ w.plan.requests g, w.dim j ≤ e*n := by
  intro w r
  exact ⟨r.sound,(common_necessary D f hi s hs J R b x y r₁ t k field a).trans r.sound.symm.subset,
    r.short,Work.trace_price _ (commonRun_trace D f hi s hs J R b x y r₁ t k field a data meet joint) g⟩

variable (c : GeneratorCoset S) (he : c.solutions = commonTest D f hi s hs J R b x y r₁ t k field a)
    (B : Finset (Heavy A w u)) (hb : B ∈ nodeBatches D J r₁ t)

omit [Finite V] [Module (ZMod p) V] [IsScalarTower (ZMod p) F V] in
include he hb in
theorem common_source (g : S) (hg : g ∈ listGroup c.generators) :
    g ∈ Batch.homogeneous (batchSection D f hi s hs B R b x field a)
      (complementMap D f B).ker (rowPermutation D f hi B R x t k) := by
  have ha : c.rep ∈ commonTest D f hi s hs J R b x y r₁ t k field a := he ▸ mem_rightSet_self _ _
  have hv : g*c.rep ∈ commonTest D f hi s hs J R b x y r₁ t k field a :=
    he ▸ (mul_mem_rightSet g _ _).mpr hg
  exact Step.difference _ _ _ (initialStep D f hi s hs B R b x y field a) (ha B hb) (hv B hb)

end Chart

end Mixed
end GI.LogSquared.Positions
end

