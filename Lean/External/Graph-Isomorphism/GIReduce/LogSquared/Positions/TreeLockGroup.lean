module

public import GIReduce.LogSquared.Positions.TreeFocusSeparation
public import GIReduce.LogSquared.Positions.TreeCover

@[expose] public section

/-!
# The restricted product on the locked group is faithful even for an empty batch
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

abbrev lockGroup := (complementMap D f B).ker.comap (commonGroup D f hi B R x).subtype

abbrev focusMap := f.comp (commonGroup D f hi B R x).subtype

abbrev lockMap := (focusMap D f hi B R x).comp (lockGroup D f hi B R x).subtype

theorem lock_faithful : (Focus.names (productNamed D) (lockMap D f hi B R x) B).Central := by
  intro g h
  have he : g = 1 := by
    apply Subtype.ext
    apply Subtype.ext
    apply hi
    change f g.val.val = f 1
    rw [map_one]
    funext j
    by_cases hj : j ∈ B
    · exact (product_idle D (f g.val.val) j).mp (h ⟨j,hj⟩)
    · have hk : complementMap D f B g.val.val = 1 := g.property
      exact congrFun (congrArg Prod.fst hk) ⟨j,hj⟩
  rw [he]
  exact Subgroup.one_mem _

variable (P : Subgroup S) (hP : P ≤ commonGroup D f hi B R x)
    (hB : P ≤ (complementMap D f B).ker)

def inLock : P →* lockGroup D f hi B R x :=
  (Subgroup.inclusion hP).codRestrict _ (fun g => hB g.property)

omit [DecidableEq X] in
theorem lock_range :
    ((lockMap D f hi B R x).comp (inLock D f hi B R x P hP hB)).range = P.map f := by
  change (f.comp P.subtype).range = _
  rw [MonoidHom.range_comp,Subgroup.subtype_range]

end Chart

end Mixed
end GI.LogSquared.Positions
end

