module

public import GITheory.Position.Budget.Rows

@[expose] public section

/-!
# Counting all row pairs, with one call per target coset

The global subgroup index bounds the number of right cosets meeting
any specified transporter, whether or not that transporter is empty.
-/

namespace GI.Position.BudgetTest

universe v

variable {S : Type*} [Group S] {A X : Type v} [Group A] [DecidableEq X]
  (xs : List X) (t : ℕ)

def charge (n t : ℕ) := 3 * rowLog n t + t * (t+1)

def pairSum (cost : Row X → Row X → ℕ) :=
  (((rows xs t) ×ˢ (rows xs t)).map (Function.uncurry cost)).sum

theorem pairSum_le (hx : ∀ i, i ∈ xs) (cost : Row X → Row X → ℕ) {k : ℕ}
    (hc : ∀ a b, Admissible xs.length t a → Admissible xs.length t b → cost a b ≤ k) :
    pairSum xs t cost ≤ 2^(2 * rowLog xs.length t) * k := by
  let ys := ((rows xs t) ×ˢ (rows xs t)).map (Function.uncurry cost)
  have h : ∀ x ∈ ys, x ≤ k := by
    intro x hx'
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := List.mem_map.mp hx'
    rw [List.mem_product,mem_rows xs t hx,mem_rows xs t hx] at hab
    exact hc a b hab.1 hab.2
  refine (List.sum_le_length_nsmul ys k h).trans ?_
  rw [smul_eq_mul, show ys.length = (rows xs t).length * (rows xs t).length by
    simp only [ys,List.length_map,List.length_product],two_mul,pow_add]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (rows_length _ _) (rows_length _ _))

theorem calls [Finite X] (hx : ∀ i, i ∈ xs) (hn : xs.length = Nat.card X)
    (f : S →* Wreath A X) (hl : ∀ i, Nat.card (WreathAction.localMap f i).range ≤ 2^t)
    (cost : Row X → Row X → ℕ)
    (hc : ∀ a b, Admissible (Nat.card X) t a → Admissible (Nat.card X) t b →
      cost a b ≤ (kernel f b).index) :
    pairSum xs t cost ≤ 2^charge (Nat.card X) t := by
  have h := pairSum_le xs t hx cost (k := 2^(rowLog (Nat.card X) t + t*(t+1))) (by
    intro a b ha hb
    rw [hn] at ha hb
    exact (hc a b ha hb).trans (price_index t f hl hb))
  rw [hn,← pow_add] at h
  exact h.trans (le_of_eq (congrArg ((2:ℕ)^·) (by unfold charge; omega)))

end GI.Position.BudgetTest
