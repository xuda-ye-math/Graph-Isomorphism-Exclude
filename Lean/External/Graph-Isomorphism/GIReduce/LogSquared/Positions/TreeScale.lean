module

public import GIReduce.LogSquared.Positions.TreeBound

@[expose] public section

/-!
# One integer threshold for enumeration, seed selection and all descendants
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
variable {G I X : Type} [Group G] [DecidableEq I] [Fintype I] {A : Named G I}

/-- Round the square root up by at most one, also at a perfect square. -/
def cutoff (a v e : ℕ) := max (2*e) ((a*v).sqrt+1)

theorem cutoff_pos (a v e : ℕ) : 0 < cutoff a v e :=
  lt_of_lt_of_le (Nat.succ_pos _) (le_max_right _ _)

theorem cutoff_cap (a v e : ℕ) : 2*e ≤ cutoff a v e := le_max_left _ _

theorem cutoff_price (a v e : ℕ) :
    cutoff a v e ≤ 2*e + (a*v).sqrt + 1 := by unfold cutoff; omega

theorem depth_price {a v M : ℕ} (hM : (a*v).sqrt+1 ≤ M) :
    v * (2*a/M) ≤ 2*((a*v).sqrt+1) := by
  let k := (a*v).sqrt + 1
  have hs : a*v ≤ k*k := (Nat.lt_succ_sqrt _).le
  apply Nat.le_of_mul_le_mul_right _ ((Nat.succ_pos _).trans_le hM)
  calc
    _ = v*((2*a/M)*M) := Nat.mul_assoc _ _ _
    _ ≤ v*(2*a) := Nat.mul_le_mul_left v (Nat.div_mul_le_self _ _)
    _ = 2*(a*v) := by ring
    _ ≤ 2*(k*M) := Nat.mul_le_mul_left 2 (hs.trans (Nat.mul_le_mul_left _ hM))
    _ = 2*k*M := (Nat.mul_assoc _ _ _).symm

namespace Plan
variable {P : Plan A X} (h : P.Valid)
variable [∀ i, Finite (A.E i)] {r : ℕ} (hw : ∀ i, A.width i ≤ r)
    (hk : Fintype.card I + 1 ≤ 2^r)

def factor (m : ℕ) := 2 * (40 + 8*m)

include h hw hk in
theorem frame_tree (hr : 1 ≤ r) (work : X → ℕ) (a : ℕ)
    (bill : ∀ x, work x ≤ a * P.weight x + ((P.children x).map work).sum)
    (x : X) (hc : P.M = cutoff (P.amount x) (r*(P.t+1)) P.e) :
    work x ≤ 2^(factor P.extra * ((P.amount x * (r*(P.t+1))).sqrt+1)) *
      (a * P.weight x) := by
  refine (aggregate h hw hk work a bill x _ le_rfl).trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) ?_))
  have hl : (P.amount x * (r*(P.t+1))).sqrt+1 ≤ P.M := hc.symm ▸ le_max_right _ _
  refine (Nat.mul_le_mul_right (P.rank x) (price P.t P.extra r hr)).trans ?_
  rw [Nat.mul_assoc]
  refine (Nat.mul_le_mul_left _ (depth_price hl)).trans_eq ?_
  unfold factor
  ring

end Plan

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

