module

public import GIReduce.LogSquared.Positions.TreeRoot

@[expose] public section

/-!
# Covering every low-movement subgroup by one batch and all of its tests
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

variable [DecidableEq X] 

theorem covered_product (J : Finset (Heavy A w u)) (r t m : ℕ)
    (Y : Subgroup (HeavyProduct D))
    (hj : ∀ y ∈ Y, ∀ i ∉ J, y i = 1) (hy : (productNamed D).movement Y ≤ 4*t) :
    ∃ B ∈ FrameTree.batches (activeBits D) J (rootCut D r t) t,
      (∀ y ∈ Y, ∀ i ∉ B, y i = 1) ∧
      ∀ x z : (productNamed D).Frame, (productNamed D).allowed t m x →
        (productNamed D).allowed t m z →
        FrameTree.tags (A := productNamed D) x ∪ FrameTree.tags (A := productNamed D) z ⊆ B →
        (B,x,z) ∈ treePairs D J r t m := by
  classical
  have hs : (productNamed D).support Y ⊆ J := by
    intro i hi
    obtain ⟨y,h,v,hv⟩ := (Finset.mem_filter.mp hi).2
    by_contra hn
    exact hv ((product_idle D y i).mpr (hj y h i hn) v)
  obtain ⟨B,hb,hc⟩ := FrameTree.covers (activeBits D) J (rootCut D r t) t hs
    (((productNamed D).support_le Y).trans hy)
  refine ⟨B,hb,?_,fun x z hx hz hh =>
    (FrameTree.pairs_iff _ _ _ _ _ _ _ _ _).mpr ⟨hb,hx,hz,hh⟩⟩
  intro y h i hi
  apply (product_idle D y i).mp
  intro v
  by_contra hn
  exact hi (hc (Finset.mem_filter.mpr ⟨Finset.mem_univ _,y,h,v,hn⟩))

end Chart

end Mixed
end GI.LogSquared.Positions
end

