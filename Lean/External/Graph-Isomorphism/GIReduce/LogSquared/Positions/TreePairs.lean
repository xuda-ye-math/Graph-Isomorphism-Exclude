module

public import GIReduce.LogSquared.Positions.TreeBatches

@[expose] public section

/-!
# Enumerating the actual ordered frame pairs, with repetitions
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace FrameTree
variable {I : Type} [DecidableEq I] (u : I → ℕ)
variable {G : Type} [Group G] [Fintype I] {A : Named G I}
    (D : A.Catalogue) (J : Finset I) (M t m : ℕ)

def tags (x : A.Frame) :=
  (x.1.map Sigma.fst).toFinset ∪ (x.2.map Sigma.fst).toFinset

abbrev Ticket (A : Named G I) := Finset I × A.Frame × A.Frame

def pairs : List (Ticket A) :=
  (batches u J M t ×ˢ (D.rows t m ×ˢ D.rows t m)).filter
    (fun q => decide (tags (A := A) q.2.1 ∪ tags (A := A) q.2.2 ⊆ q.1))

theorem pairs_iff (B : Finset I) (x y : A.Frame) :
    (B,x,y) ∈ pairs u D J M t m ↔ B ∈ batches u J M t ∧ A.allowed t m x ∧ A.allowed t m y ∧
      tags (A := A) x ∪ tags (A := A) y ⊆ B := by
  simp only [pairs,List.mem_filter,List.mem_product,D.rows_iff,decide_eq_true_eq,and_assoc]

def pairBits (r t m : ℕ) := 4*r*t + 2*((2*r+2)*(4*t+m))

variable [∀ i, Finite (A.E i)] {r : ℕ} (hw : ∀ i, A.width i ≤ r)
    (hk : Fintype.card I + 1 ≤ 2^r)

include hw hk in
theorem pair_count : (pairs u D J M t m).length ≤ 2^pairBits r t m := by
  have h := Nat.le_of_succ_le hk
  have hl : (D.rows t m).length ≤ 2^((2*r+2)*(4*t+m)) := by
    rw [mul_add,pow_add]
    exact (D.rows_length t m).trans (Nat.mul_le_mul (D.size hw h _) (D.size hw h _))
  unfold pairs
  refine (List.length_filter_le _ _).trans ?_
  rw [List.length_product,List.length_product,pairBits,two_mul,pow_add,pow_add]
  exact Nat.mul_le_mul (count u J M t ((Nat.succ_le_succ J.card_le_univ).trans hk))
    (Nat.mul_le_mul hl hl)

theorem price (r : ℕ) (hr : 1 ≤ r) :
    pairBits r t m + 4 ≤ (40 + 8*m)*(r*(t+1)) := by
  unfold pairBits
  nlinarith [Nat.mul_le_mul_right t hr,Nat.mul_le_mul_right m hr,
    Nat.zero_le (m*r*t)]

end FrameTree

end Mixed
end GI.LogSquared.Positions
end

