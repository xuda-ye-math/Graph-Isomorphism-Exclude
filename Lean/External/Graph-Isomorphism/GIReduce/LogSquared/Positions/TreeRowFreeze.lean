module

public import GIReduce.LogSquared.Positions.TreeFullPull

@[expose] public section

/-!
# Freeze the complementary pins inside the row stabilizer to recover the full kernel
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

variable [Fintype ι] [DecidableEq S]
variable (q : Success R (initialKernel D f hi B R) x y)

def onStabilizer := f.comp (rowInclusion D f hi B R x t k i)

omit [Fintype ι] [DecidableEq S] in
theorem onStabilizer_injective : Function.Injective (onStabilizer D f hi B R x t k i) :=
  hi.comp ((commonGroup D f hi B R x).subtype_injective.comp
    (rowLabels D f hi B R x t k i).subtype_injective)

def frozenRow := freeze D (onStabilizer D f hi B R x t k i)
  (onStabilizer_injective D f hi B R x t k i) (rowListAt D f hi B R x y t k i q) Bᶜ

theorem frozenRow_eq : listGroup (frozenRow D f hi B R x y t k i q) =
    (rowProjection D f hi B R x t k i).rangeRestrict.ker := by
  rw [frozenRow,outside_eq D _ _ _ (rowListAt_top D f hi B R x y t k i q)]
  ext g
  rw [MonoidHom.mem_ker,MonoidHom.mem_ker,Subtype.ext_iff]
  rfl

theorem frozenRow_length : (frozenRow D f hi B R x y t k i q).length ≤
    Fintype.card D.lifted.Point ^ 2 := freeze_count _ _ _ _ _

def pullRow {A : Set (rowImage D f hi B R x t k i)} (a : Stack.Reply A) :=
  preimageReply (rowProjection D f hi B R x t k i).rangeRestrict _ _
    (rowLift_ok D f hi B R x y t k i q) (frozenRow_eq D f hi B R x y t k i q)
    (rowDomain D f hi B R x t k i) a

end Chart

end Mixed
end GI.LogSquared.Positions
end

