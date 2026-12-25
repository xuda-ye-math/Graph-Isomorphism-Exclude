module

public import GIReduce.Table.Fixed.Split.Count

@[expose] public section

/-!
# One splitter supplies both group algorithms

The charge for the initial subgroup path and the full refinement of
the remaining interval are each polynomial multiples of the cost of
one normal-subgroup test. The original auxiliary and query limits stay
unchanged.
-/

namespace GI.Tables.Fixed.Splitter

open GI.Bound

variable {d k : ℕ} (D : Splitter d k) (x : ImageTask d k) (r : Rates)

def cost : Monomial :=
  (Monomial.mk 0 (2 + r.operation)).plus ((Monomial.mk 0 3).product r.localPrice.work)

def rates := supplement r (cost r)

theorem price_bound :
    x.b ^ 2 * x.N ^ r.operation +
      x.b ^ 2 * 2 * r.localPrice.work.eval (Scales.mk d).P x.N ≤
      (rates r).localPrice.work.eval (Scales.mk d).P x.N := by
  have hp := (Scales.mk d).P_pos
  have h := le_trans (by decide : 2 ≤ 16) x.min_size
  have he := Monomial.plus_eval r.localPrice.work (cost r) hp h
  apply le_trans _ ((Nat.le_add_left _ _).trans he)
  apply le_trans _ (Monomial.plus_eval _ _ hp h)
  rw [Monomial.product_eval]
  have h₁ := Nat.pow_le_pow_left x.rows 2
  apply Nat.add_le_add
  · rw [Monomial.eval, Nat.pow_zero, Nat.one_mul, Nat.pow_add]
    exact Nat.mul_le_mul_right _ h₁
  · apply Nat.mul_le_mul_right
    rw [Monomial.eval, Nat.pow_zero, Nat.one_mul]
    exact Size.mul h₁ (Size.one h)

theorem finder_price (h : D.Priced r) : D.finder.Priced (rates r) := by
  intro x
  have he := D.first_cost x (h x) (Node.top x) (Node.proper x)
  apply le_trans he
  apply le_trans _ (price_bound x r)
  apply le_trans _ (Nat.le_add_left _ _)
  exact Nat.mul_le_mul_right _ ((Node.top x).rank_bound.trans
    (Nat.le_mul_of_pos_right _ (by decide : 0 < 2)))

theorem affine_price (h : D.Priced r) (ha : (D.affine r).AbelianBound) : (D.affine r).Priced (rates r) := by
  intro x F hf
  have he := D.above_cost x (h x) F (D.above_sizes x r ha F hf)
  dsimp only [affine]
  cases hy : D.above x F with
  | mk tail z =>
    rw [hy] at he
    exact le_trans (Nat.add_le_add_left he _) (price_bound x r)

end GI.Tables.Fixed.Splitter
