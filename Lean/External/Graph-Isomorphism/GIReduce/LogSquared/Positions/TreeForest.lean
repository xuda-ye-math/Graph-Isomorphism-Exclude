module

public import GIReduce.LogSquared.Positions.TreePotential

@[expose] public section

/-!
# Counting heterogeneous frame trees through all changes of product
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
namespace Levels

/-- One invocation can use different groups, fields and position types from
all of its successors. The ledger keeps repeated entries in the successor list.
The terminal constructor covers enumeration outside the frame recursion. -/
inductive Run (m E : ℕ) : ℕ → Bill → Prop
  | terminal {k : ℕ} {z : Bill} (small : z.work ≤ z.weight) : Run m E k z
  | tree {G I X : Type} [Group G] [DecidableEq I] [Fintype I] {A : Named G I}
      [∀ i, Finite (A.E i)] {P : Plan A X} (valid : P.Valid)
      {r : ℕ} (hr : 1 ≤ r) (hw : ∀ i, A.width i ≤ r) (hk : Fintype.card I + 1 ≤ 2^r)
      (extra : P.extra = m) (x : X)
      (cut : P.M = cutoff (P.amount x) (r*(P.t+1)) P.e)
      {k q : ℕ} (size : P.amount x * (r*(P.t+1)) ≤ q)
      (next : X → List Bill) (cost : X → ℕ)
      (bill : ∀ y, cost y ≤ P.weight y + ((next y).map Bill.work).sum +
        ((P.children y).map cost).sum)
      (transfer : ∀ y, ((next y).map Bill.weight).sum ≤ 2^E * P.weight y)
      (contract : ∀ y z, z ∈ next y → 2*z.mass ≤ q)
      (run : ∀ y z, z ∈ next y → Run m E k z) :
      Run m E (k+1) ⟨q,P.weight x,cost x⟩

theorem total {m E k : ℕ} {z : Bill} (h : Run m E k z) :
    z.work ≤ 2^reserve m E k z.mass * z.weight := by
  induction h with
  | terminal small => exact small.trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide)))
  | @tree G I X _ _ _ A _ P valid r hr hw hk extra x cut k q size next cost bill
      transfer contract _ ih =>
    let a := reserve m E k (q/2)
    have hnext (y : X) (w : Bill) (hw : w ∈ next y) : w.work ≤ 2^a * w.weight :=
      (ih y w hw).trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide)
        (mono m E k (by have := contract y w hw; omega))))
    have hbill (y : X) := (bill y).trans (Nat.add_le_add_right
      (combine _ a E _ (hnext y) (transfer y)) _)
    refine (Plan.frame_tree valid hw hk hr cost _ hbill x cut).trans ?_
    rw [← mul_assoc,← pow_add,extra]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (spend m E k size))

end Levels

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

