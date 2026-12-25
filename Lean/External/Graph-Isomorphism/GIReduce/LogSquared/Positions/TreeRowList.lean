module

public import GIReduce.LogSquared.Positions.TreeRowDomains
public import GIReduce.LogSquared.Positions.TreeIndexList

@[expose] public section

/-!
# Generate the actual stabilizer and complementary image from the successful preliminary call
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

abbrev indexEq : DecidableEq (FrameIndex D B t k) := by
  let _ : ∀ j, DecidableEq ((productNamed D).V j) :=
    vectorEq D (assignment D) (assignment_fixed D)
  let _ : ∀ j, DecidableEq ((productNamed D).covectors j) :=
    formEq D (assignment D) (assignment_fixed D)
  let _ : DecidableEq (productNamed D).Vectors := inferInstanceAs (DecidableEq (Σ j, (productNamed D).V j))
  let _ : DecidableEq (productNamed D).Forms := inferInstanceAs (DecidableEq (Σ j, (productNamed D).covectors j))
  let _ : DecidableEq (productNamed D).Frame := inferInstanceAs (DecidableEq (List (productNamed D).Vectors × List (productNamed D).Forms))
  unfold FrameIndex Batch.Index
  infer_instance

attribute [local instance] indexEq

abbrev indexType : Fintype (FrameIndex D B t k) :=
  Batch.enumeration (rootRoster D) B t k

attribute [local instance] indexType

variable (q : Success R (initialKernel D f hi B R) x y)

def rowListAt := stabRows q.gens (rowPermutation D f hi B R x t k) i

theorem rowListAt_top : listGroup (rowListAt D f hi B R x y t k i q) = ⊤ :=
  stabRows_generated _ _ _ q.top

theorem rowListAt_length :
    (rowListAt D f hi B R x y t k i q).length ≤
      ((rootRoster D).rows t k).length * (2*q.gens.length) :=
  (stabRows_length _ _ _).trans
    (Nat.mul_le_mul_right _ (index_count (rootRoster D) B t k))

def imageListAt := (rowListAt D f hi B R x y t k i q).map
  (rowProjection D f hi B R x t k i).rangeRestrict

theorem imageListAt_top : listGroup (imageListAt D f hi B R x y t k i q) = ⊤ := by
  rw [imageListAt,listGroup_map,rowListAt_top,Subgroup.map_top]
  exact MonoidHom.range_eq_top.mpr (rowProjection D f hi B R x t k i).rangeRestrict_surjective

end Chart

end Mixed
end GI.LogSquared.Positions
end

