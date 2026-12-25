module

public import GIReduce.LogSquared.Positions.TreeImage
public import GIReduce.LogSquared.Positions.TreePullGenerators
public import GIReduce.LogSquared.Positions.BlockBuild

@[expose] public section

/-!
# The initial kernel fixes each row and generates its residual image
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

def fixedRow (g : initialKernel D f hi B R) : rowLabels D f hi B R x t k i := by
  have hg : g.val ∈ commonGroup D f hi B R x := by
    refine (R.batchGroup_iff _ _ _).mpr ⟨Subgroup.mem_top _,1,?_⟩
    rw [R.move_basic]
    exact R.orbitSpan_preserved _ x _ g.property
  exact ⟨⟨g.val,hg⟩,kernel_fixes D f hi B R x t k _ g.property i⟩

def rowResidual := residualList (initialKernel D f hi B R)
  (rowProjection D f hi B R x t k i).rangeRestrict (fixedRow D f hi B R x t k i)
  _ (kernel_output D f hi s hs B R.action b).1.generated

theorem rowResidual_eq : listGroup (rowResidual D f hi s hs B R b x t k i) =
    rowKernel D f hi B R x t k i := by
  apply residual_group _ (rowInclusion D f hi B R x t k i)
  · exact (commonGroup D f hi B R x).subtype_injective.comp
      (rowLabels D f hi B R x t k i).subtype_injective
  · exact fun _ => rfl

theorem rowResidual_count : (rowResidual D f hi s hs B R b x t k i).length ≤
    Fintype.card D.lifted.Point ^ 2 := by
  rw [rowResidual,residual_length]
  exact (kernel_output D f hi s hs B R.action b).2.2.1

def rowPeriod := 2^(2 * ∑ j ∈ B, (productNamed D).width j)

omit [Fintype ι] [DecidableEq S] [DecidableEq F] in
theorem rowBounds : Blocks.Sections.Bounds (rowKernel D f hi B R x t k i) (batchCap D B)
    (rowPeriod D B) := image_bounds D f hi B R x t k i

end Chart

end Mixed
end GI.LogSquared.Positions
end

