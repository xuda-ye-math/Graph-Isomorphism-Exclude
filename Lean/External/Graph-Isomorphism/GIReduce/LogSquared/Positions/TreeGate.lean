module

public import GIReduce.LogSquared.Positions.TreeRanks

@[expose] public section

/-!
# Comparing the initial frame threshold with the permitted scan exponent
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

def scanBits (A : Layout G X ι) (w : ι → ℕ) (r t : ℕ) :=
  (2*(t+1)+6)*(LinearLayout.mass A w + r^2)

def rootCut (r t : ℕ) :=
  FrameTree.cutoff (initialMass D) (r*(t+1)) ((r+1)*r)

include h in
theorem initial_quadratic (t : ℕ) :
    initialMass D * (r*(t+1)) ≤ 2*(t+1)*r^2*LinearLayout.mass A w := by
  have hr := h.width
  have hl : initialMass D ≤ (2*r)*LinearLayout.mass A w :=
    (initial_mass_bound D h).trans (Nat.mul_le_mul_right _ (by omega))
  exact (Nat.mul_le_mul_right _ hl).trans_eq (by ring)

omit [DecidableEq X] in
theorem small_width (t : ℕ) (ht : r ≤ t) :
    (r+1)*LinearLayout.mass A w ≤ scanBits A w r t :=
  Nat.mul_le_mul (by omega) (Nat.le_add_right _ _)

include h in
theorem rootCut_le (t : ℕ) : rootCut D r t ≤ scanBits A w r t := by
  have hr := h.width
  have hs := FrameTree.Levels.root (initial_quadratic D h t)
  refine (FrameTree.cutoff_price _ _ _).trans ?_
  unfold scanBits
  nlinarith

include h in
theorem large_scan (t : ℕ) (hl : 2^scanBits A w r t < labelCount D) :
    t < r ∧ rootCut D r t < initialMass D := by
  have hh := initial_order D
  rw [← labelCount_eq] at hh
  have ha : scanBits A w r t < initialMass D := by
    by_contra! hn
    exact hl.not_ge (hh.trans (Nat.pow_le_pow_right (by decide) hn))
  refine ⟨?_,(rootCut_le D h t).trans_lt ha⟩
  by_contra! hn
  exact ha.not_ge ((initial_mass_bound D h).trans (small_width t hn))

end Chart

end Mixed
end GI.LogSquared.Positions
end

