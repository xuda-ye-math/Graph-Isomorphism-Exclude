module

public import GIReduce.LogSquared.Positions.TreeResidualSolve

@[expose] public section

/-!
# Translate the target back to the candidate subgroup and discard the low-movement join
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

variable (c : GeneratorCoset S) (he : c.solutions =
  commonTest D f hi s hs J R b x y r₁ t Test.familyCap field a)

open GI.FiniteAlgebra.Transport

def residualSet : Set (listGroup c.generators) :=
  {g | g.val ∈ mixedSet R.action C x ((R.move c.rep 1).symm y)}

include he in
theorem residual_image :
    (fun g : listGroup c.generators => g.val * c.rep) '' residualSet R x y c =
      mixedSet R.action C x y := by
  ext g
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (Batch.shifted R x y c.rep 1 z.val).mpr hz
  · intro hg
    have hv := common_necessary D f hi s hs J R b x y r₁ t Test.familyCap field a hg
    rw [← he] at hv
    refine ⟨⟨g*c.rep⁻¹,hv⟩,(Batch.shifted R x y c.rep 1 (g*c.rep⁻¹)).mp ?_,
      inv_mul_cancel_right _ _⟩
    rwa [inv_mul_cancel_right]

variable (main : CFSG) (hj : ∀ g ∈ listGroup c.generators, ∀ i ∉ J, f g i = 1)
include he main hj in
theorem residual_invariant :
    ∀ z ∈ (sourceNames D f c).core t, ∀ g, z*g ∈ residualSet R x y c ↔
      g ∈ residualSet R x y c := by
  intro z hz g
  have hv := core_fixes D f hi s hs J R b x y r₁ t field a c he main hj hz
  have hx : R.action.subspaces.act (rowSpan F (cyclicRows a x)) z.val =
      rowSpan F (cyclicRows a x) := hv
  simp only [residualSet,Set.mem_ofPred_eq,Subgroup.coe_mul,mixedSet_eq R.action a R.commutes,
    RightAction.act_mul,hx]

end Chart

end Mixed
end GI.LogSquared.Positions
end

