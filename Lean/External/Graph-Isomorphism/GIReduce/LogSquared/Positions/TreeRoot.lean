module

public import GIReduce.LogSquared.Positions.TreeTransversal
public import GIReduce.LogSquared.Positions.TreeVisits

@[expose] public section

/-!
# The actual frame list at a large independent product and on its complements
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

def rootRoster : (productNamed D).Catalogue :=
  roster D (assignment D) (assignment_fixed D)

variable (J : Finset (Heavy A w u)) (r t m : ℕ)

def treePairs := FrameTree.pairs (activeBits D) (rootRoster D) J (rootCut D r t) t m

theorem treePairs_count (h : LinearLayout A w u r p) :
    (treePairs D J r t m).length ≤ 2^((40+8*m)*(r*(t+1))) := by
  have hw := (product_limits D h).2
  have hk : Fintype.card (Heavy A w u) + 1 ≤ 2^r :=
    (Nat.le_succ _).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) hw.1))
  let _ : ∀ i, Finite ((productNamed D).E i) := fun i =>
    inferInstanceAs (Finite (D.chart (A.color i.val)).F)
  exact (FrameTree.pair_count _ _ _ _ _ _ hw.2 hk).trans (Nat.pow_le_pow_right
    (by decide) ((Nat.le_add_right _ _).trans (FrameTree.price t m r (by have := h.width; omega))))

theorem treePairs_cap (h : LinearLayout A w u r p)
    (ha : rootCut D r t < ∑ i ∈ J, activeBits D i)
    (q : FrameTree.Ticket (productNamed D)) (hq : q ∈ treePairs D J r t m) :
    q.1 ⊆ J ∧ rootCut D r t ≤ 2 * ∑ i ∈ q.1, activeBits D i ∧
      batchCap D q.1 ≤ 2^(2*(scanBits A w r t + 4*t*((r+1)*r))) := by
  obtain ⟨hb,hd,hc⟩ := FrameTree.bounds (activeBits D) J (rootCut D r t) t
    (FrameTree.cutoff_cap _ _ _) (fun i _ => maximum_bound D h i) ha
    ((FrameTree.pairs_iff _ _ _ _ _ _ _ _ _).mp hq).1
  exact ⟨hb,hd,Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (hc.trans (Nat.add_le_add_right (rootCut_le D h t) _)))⟩

end Chart

end Mixed
end GI.LogSquared.Positions
end

