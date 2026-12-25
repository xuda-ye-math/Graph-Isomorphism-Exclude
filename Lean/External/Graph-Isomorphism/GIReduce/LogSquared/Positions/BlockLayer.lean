module

public import GIReduce.LogSquared.Positions.BlockSquares

@[expose] public section

/-!
# A radical grade with its own subgroup, ordered block requests and affine dimension
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Blocks
open Discrepancy FrameTree.Levels
variable {F E : Type} [Field F] [Group E] {N : Subgroup E} [N.Normal]

structure Grade (F : Type) [Field F] {E : Type} [Group E] (N : Subgroup E) [N.Normal] where
  L : Subgroup E
  I : Type
  [eqI : DecidableEq I]
  centers : Centers F (L ⧸ N.subgroupOf L) I
  [eqIso : ∀ i j, DecidableEq (Iso centers i j)]
  quotient : List (L ⧸ N.subgroupOf L)
  shape : Shape I
  labels : List I
  dim : ℕ
  affine : ℕ

attribute [instance] Grade.eqI Grade.eqIso

namespace Grade

variable (d : Grade F N)

def semi := schedule d.centers d.quotient d.shape d.labels
def line := if d.affine = 0 then [] else [d.affine+1]
def budget := d.semi ++ d.line

structure Fits (m : ℕ) : Prop where
  ranks : ∀ i ∈ d.labels, d.shape.left i ≤ d.shape.width i
  blocks : (d.labels.map d.shape.size).sum ≤ d.dim
  bound : d.affine ≤ d.dim
  room : 0 < d.affine → d.dim < m

variable {d} {m : ℕ} (h : d.Fits m)

include h in
theorem line_price : squares d.line ≤ 4*d.dim^2 ∧ ∀ n ∈ d.line, n ≤ m := by
  have ha := h.bound
  unfold line
  split
  · exact ⟨Nat.zero_le _,by simp⟩
  · rename_i hn
    have hh := h.room (by omega)
    refine ⟨?_,by simp; omega⟩
    change (d.affine+1)^2 + 0 ≤ _
    have he : d.affine+1 ≤ 2*d.dim := by omega
    rw [add_zero]
    exact (Nat.pow_le_pow_left he 2).trans_eq (by ring)

end Grade

end Blocks

end Mixed
end GI.LogSquared.Positions
end

