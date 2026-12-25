module

public import GIReduce.LogSquared.Positions.TreeDualRootPanel

@[expose] public section

/-!
# Start the recursion with the original solvable permutation image
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open Module GI.LogSquared.Models FrameTree
variable {p r d : ℕ} [Fact p.Prime] {Y α : Type} (A : RootFamily p r)
    (j : Cyclic (ZMod p) (Full A.T Y) d α)
    (hs : Group.IsSolvable (perm j.incl).toPerm.range)

def emptyFamily (p r : ℕ) : Empty → PassiveFactor p r := Empty.elim

def RootFamily.input : Instance p Y A.limits := ⟨A.panel,d,α,j⟩

def RootFamily.base : PassiveData (perm j.incl).toPerm.range Y (emptyFamily p r) where
  base := (perm j.incl).toPerm.range.subtype
  solvable := by rw [Subgroup.subtype_range]; exact hs
  factor i := Empty.elim i
  joint x hx _ := Subtype.ext hx

def RootFamily.initial :
    FrameData (A.input j) Y (emptyFamily p r) A.widthSum (r * A.widthSum) where
  atlas := A.atlas
  passive := A.base j hs
  sum := by
    rw [Finset.univ_eq_empty,Finset.sum_empty,Nat.zero_add]
    exact A.atlas_width.le
  score := A.score_bound

theorem RootFamily.tuned (hr : 0 < r) : (A.input j).Tuned :=
  (A.input j).tuned_of_cut hr rfl

theorem RootFamily.area : (A.input j).area ≤ scale (32*r) threshold * (r*A.widthSum) := by
  have h := A.order_bound.trans A.score_bound
  change A.amount * (r*(threshold+1)) ≤ _
  rw [Nat.mul_comm A.amount]
  exact Nat.mul_le_mul ((Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left r (by decide : 0 < 32))).trans
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 65))) h

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

