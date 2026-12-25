module

public import GIReduce.LogSquared.Positions.TreeWeight

@[expose] public section

/-!
# A weighted bound for arbitrary calls and early exits in one frame tree
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
variable {G I X : Type} [Group G] [DecidableEq I] [Fintype I] {A : Named G I}

namespace Plan
variable {P : Plan A X} (h : P.Valid)

variable [∀ i, Finite (A.E i)] {r : ℕ} (hw : ∀ i, A.width i ≤ r)
    (hk : Fintype.card I + 1 ≤ 2^r)

def rate (P : Plan A X) (r : ℕ) := pairBits r P.t P.extra + 4

/- A surcharge paid once at each visited node, including a possible
residual comparison, is allowed even at the root. -/
include h hw hk in
theorem aggregate (work : X → ℕ) (a : ℕ)
    (bill : ∀ x, work x ≤ a * P.weight x + ((P.children x).map work).sum)
    (x : X) (d : ℕ) (hd : P.rank x ≤ d) :
    work x ≤ 2^(P.rate r*d) * (a * P.weight x) := by
  induction d generalizing x with
  | zero =>
    have he : P.children x = [] := by
      by_contra hn
      obtain ⟨y,hy⟩ := List.exists_mem_of_ne_nil _ hn
      have := decreases h hy
      omega
    simpa [he] using bill x
  | succ d ih =>
    let z := 2^(P.rate r*d)
    let b := pairBits r P.t P.extra + 3
    have hc : ((P.children x).map work).sum ≤ z*(a*(2^b * P.weight x)) := by
      refine (List.sum_le_sum (g := fun y => z*(a*P.weight y))
        (fun y hy => ih y (by have := decreases h hy; omega))).trans ?_
      rw [List.sum_map_mul_left,List.sum_map_mul_left]
      exact Nat.mul_le_mul_left z (Nat.mul_le_mul_left a (branch h hw hk x))
    have hz : 1 ≤ z * 2^b := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))
    refine (bill x).trans ((Nat.add_le_add (Nat.le_mul_of_pos_left _ hz) hc).trans_eq ?_)
    rw [Nat.mul_succ,pow_add 2 (P.rate r*d)]
    change z * 2^b * (a * P.weight x) + z * (a * (2^b * P.weight x)) =
      z * 2^(b+1) * (a * P.weight x)
    rw [pow_succ]
    ring

end Plan

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

