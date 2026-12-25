module

public import GIReduce.Query.Bounds
public import GITheory.Bound.Cost.Scale

@[expose] public section

/-!
# Polynomial overhead when linking a table caller

Each requested degree plus one has already been charged to the local
computation. This pays for the number of calls, including repetitions.
The local overhead depends only on local work, so the service is never
asked to pay for the caller a second time.
-/

namespace GI.Graph.FirstPlans

variable {Q : Type*}

private theorem count_le (qs : List Q) (degree : Q → ℕ) :
    qs.length ≤ (qs.map fun q => degree q + 1).sum := by
  induction qs with
  | nil => exact le_rfl
  | cons q qs ih =>
    rw [List.length_cons, List.map_cons, List.sum_cons]
    omega

private theorem term_le (qs : List Q) (weight : Q → ℕ) (q : Q) (hq : q ∈ qs) :
    weight q ≤ (qs.map weight).sum := by
  induction qs with
  | nil => contradiction
  | cons a qs ih =>
    rw [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hq with rfl|h
    · exact Nat.le_add_right _ _
    exact (ih h).trans (Nat.le_add_left _ _)

def fee (degree charge : Q → ℕ) (d C b : ℕ) (q : Q) : ℕ :=
  C * (degree q + 2 + d + charge q)^b

theorem linked_cost (qs : List Q) (degree charge : Q → ℕ)
    (n d A k C b localWork actual : ℕ)
    (hs : (qs.map fun q => degree q + 1).sum ≤ localWork)
    (ha : actual ≤ A * (n + 2 + d + localWork)^k) :
    actual + (qs.map (fee degree charge d C b)).sum ≤
      (A+C) * (n + 2 + d + (localWork + (qs.map charge).sum)) ^ (max k (b+1)) := by
  let B := n + 2 + d + (localWork + (qs.map charge).sum)
  have hm : n + 2 + d + localWork ≤ B := by unfold B; omega
  have hp : 0 < B := by omega
  have hn : qs.length ≤ B := ((count_le qs degree).trans hs).trans (by omega)
  have hc : (qs.map (fee degree charge d C b)).sum ≤ C * B^(b+1) := by
    apply le_trans (Query.map_sum_le _ _ (C * B^b) ?_)
    · rw [Nat.pow_succ, ← Nat.mul_assoc C (B^b) B, Nat.mul_comm (C*B^b) B]
      exact Nat.mul_le_mul_right _ hn
    intro q hq
    have hd : degree q + 1 ≤ localWork := (term_le qs (fun x => degree x + 1) q hq).trans hs
    have he := term_le qs charge q hq
    apply Nat.mul_le_mul_left
    apply Nat.pow_le_pow_left
    unfold B
    omega
  rw [Nat.add_mul]
  exact Nat.add_le_add (ha.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hm k).trans
    (Nat.pow_le_pow_right hp (le_max_left _ _)))))
    (hc.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp (le_max_right _ _))))

end GI.Graph.FirstPlans
