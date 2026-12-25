module

public import GIReduce.LogSquared.Positions.TreeResidualGenerators
public import GITheory.Group.Services.Search.Lifts

@[expose] public section

/-!
# Realize both sides of the row projection on the original permutation domain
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
variable 
    (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x y : V)

open Batch
variable (t k : ℕ) (i : FrameIndex D B t k)

abbrev Complement := (∀ j : {j : Heavy A w u // j ∉ B}, component D j.val) × Unit

def pad : Complement D B →* HeavyProduct D where
  toFun g j := if h : j ∈ B then 1 else g.1 ⟨j,h⟩
  map_one' := by
    funext j
    split <;> rfl
  map_mul' g h := by
    funext j
    by_cases hj : j ∈ B <;> simp [hj]

theorem pad_injective : Function.Injective (pad D B) := by
  intro g h e
  refine Prod.ext (funext fun j => ?_) (Subsingleton.elim _ _)
  simpa only [pad,MonoidHom.coe_mk,OneHom.coe_mk,dite_eq_right j.property] using congrFun e j.val

variable [Fintype ι]

def rowDomain := ((labelDomain D f hi).restrict (commonGroup D f hi B R x)).restrict
  (rowLabels D f hi B R x t k i)

def imageDomain := labelDomain D
  ((pad D B).comp (rowImage D f hi B R x t k i).subtype)
  ((pad_injective D B).comp (rowImage D f hi B R x t k i).subtype_injective)

end Chart

end Mixed
end GI.LogSquared.Positions
end

