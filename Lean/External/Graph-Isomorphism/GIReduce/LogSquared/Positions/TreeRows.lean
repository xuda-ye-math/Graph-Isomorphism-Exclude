module

public import GIReduce.LogSquared.Positions.TreeInitial
public import GIReduce.LogSquared.Positions.TreeMarked
public import GIReduce.LogSquared.Positions.TreeCover

@[expose] public section

/-!
# The actual row family and the corrected kernel on the initial labels
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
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
variable (B : Finset (Heavy A w u))
    {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {C : Type} [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
    (R : Context F S V C) (x y : V) (t k : ℕ)

open Batch

abbrev FrameIndex := Batch.Index (productNamed D) B t k

abbrev commonGroup := sourceGroup R (initialKernel D f hi B R) x

def rowPermutation : RightAction (commonGroup D f hi B R x) (FrameIndex D B t k) :=
  (onRows (productNamed D) B t k).comap (f.comp (commonGroup D f hi B R x).subtype)

theorem kernel_fixes (g : commonGroup D f hi B R x) (hg : g.val ∈ initialKernel D f hi B R)
    (i : FrameIndex D B t k) : (rowPermutation D f hi B R x t k).act i g = i := by
  have he := ((batch_iff R.action B (label_joint D f hi) _).mp hg).1
  apply silent_row
  intro j hj
  exact (product_idle D _ _).mpr (congrFun he (⟨j,hj⟩ : B))

theorem row_lock (i : FrameIndex D B t k) (g : commonGroup D f hi B R x) :
    g ∈ localGroup (complementMap D f B).ker (rowPermutation D f hi B R x t k) i ↔
      f g.val ∈ (productNamed D).row i.val ∧ complementMap D f B g.val = 1 := by
  rw [← onRows_stabilizer (productNamed D) B t k i]
  rfl

theorem scheduled (J : Finset (Heavy A w u)) (r : ℕ)
    (hb : B ∈ FrameTree.batches (activeBits D) J (rootCut D r t) t)
    (i j : FrameIndex D B t k) :
    (B,i.val,j.val) ∈ treePairs D J r t k :=
  (FrameTree.pairs_iff _ _ _ _ _ _ _ _ _).mpr
    ⟨hb,i.property.1,j.property.1,Finset.union_subset i.property.2 j.property.2⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

