module

public import GIReduce.LogSquared.Positions.TreeResidualInitial
public import GIReduce.LogSquared.Positions.BlockPhases

@[expose] public section

/-!
# All initial row requests followed by exactly the required residual comparison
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
  (i : FrameIndex D B t Test.familyCap) (g : commonGroup D f hi B R x),
  orderedData D f hi s hs B R b x y t Test.familyCap i field a q g)
    (meet : ∀ (B : Finset (Heavy A w u)) (j : Pair (commonGroup D f hi B R x)), j.Reply)
    (joint : ∀ j : Pair S, j.Reply)

open GI.FiniteAlgebra.Transport

variable (main : CFSG)
    [eq : ∀ c : GeneratorCoset S, DecidableEq (Subgroup (listGroup c.generators))]
    (pick : ∀ c : GeneratorCoset S, GI.Supplement.Chooser ((sourceNames D f c).core t))

open Blocks.Phases
local notation "common" => commonRun D f hi s hs Finset.univ R b x y r₁ t Test.familyCap field a data meet joint
local notation "finish" => finishInitial D f hi s hs R b x y r₁ t field a main pick

def initialRun := both (common).plan finish

theorem initialRun_trace (g : ∀ i, Answer (common).Reply (response D f R x y t) i) :
    let z := (common).plan.run (left g)
    let l := (initialRun D f hi s hs R b x y r₁ t field a data meet joint main pick).requests g
    let dims := l.map (Sum.elim (common).dim (fun _ => e*n))
    dims = (common).dims (left g) ++ (if z.answer.isSome then [e*n] else []) ∧
    FrameTree.Levels.squares ((common).dims (left g)) ≤
      ((treePairs D Finset.univ r₁ t Test.familyCap).map (ticketPrice D (e*n))).sum ∧
    ∀ j ∈ (common).plan.requests (left g), (common).dim j ≤ e*n := by
  intro z l dims
  refine ⟨?_,(commonRun_correct D f hi s hs Finset.univ R b x y r₁ t Test.familyCap
    field a data meet joint (left g)).2.2.2⟩
  unfold dims l initialRun
  rw [Blocks.Phases.price]
  apply congrArg (List.append ((common).dims (left g)))
  have hc := residual_count D f hi s hs R b x y r₁ t field a main pick z (right g)
  rw [List.map_const',hc]
  split <;> rfl

end Chart

end Mixed
end GI.LogSquared.Positions
end

