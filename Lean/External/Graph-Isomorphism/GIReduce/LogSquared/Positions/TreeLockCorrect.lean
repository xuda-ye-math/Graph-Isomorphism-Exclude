module

public import GIReduce.LogSquared.Positions.TreeLockGroup

@[expose] public section

/-!
# Every element of a low movement perfect subgroup supported by the batch fixes the source up to a unit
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

variable (E : R.Corrections ⊤ (initialSpace D f hi B R x))
    (P : Subgroup S) [Group.IsPerfect P]
    (hB : P ≤ (complementMap D f B).ker)
    (hh : ∀ g ∈ P, g ∈ Batch.homogeneous E (complementMap D f B).ker
      (rowPermutation D f hi B R x t Test.familyCap))

include hh hB in
theorem correct_locked [Finite F] [Module.Finite F V] [Module.Finite F C]
    (main : CFSG) (hm : (productNamed D).movement (P.map f) ≤ 4*t) :
    ∀ g ∈ P, g ∈ mixedSet R.action C x x := by
  let _ := product_finite D
  let _ := Finite.of_injective f hi
  let _ : ∀ i, Finite ((productNamed D).E i) := fun i =>
    inferInstanceAs (Finite (D.chart (A.color i.val)).F)
  let U := initialSpace D f hi B R x
  let _ : Finite (End F U) := Module.finite_of_finite F
  let _ : Finite (RowEnd F U) := Finite.of_injective _ MulOpposite.unop_injective
  have hp : P ≤ commonGroup D f hi B R x := by
    intro g hg
    obtain ⟨v,_,rfl⟩ := hh g hg
    exact v.property
  let τ := inLock D f hi B R x P hp hB
  have hmov : (productNamed D).movement ((lockMap D f hi B R x).comp τ).range ≤ 4*t :=
    (lock_range D f hi B R x P hp hB).symm ▸ hm
  intro g hg
  let z : P := ⟨g,hg⟩
  apply R.corrects (E.carries (τ z).val) (outsideSource R (initialKernel D f hi B R) x)
  refine Focus.separate (productNamed D) (focusMap D f hi B R x) B
    (lockGroup D f hi B R x) E.unitSection τ main (lock_faithful D f hi B R x) hmov ?_ z
  intro v i
  obtain ⟨u,hu,h⟩ := homogeneous_operators E _ _
    (actual_commutation D f hi B R) (hh v.val v.property) (hB v.property)
  have he : u = (τ v).val := Subtype.ext hu
  rw [he] at h
  exact h i

end Chart

end Mixed
end GI.LogSquared.Positions
end

