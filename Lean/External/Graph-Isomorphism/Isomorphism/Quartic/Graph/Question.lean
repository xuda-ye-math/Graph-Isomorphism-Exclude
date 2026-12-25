module

public import GIModel.Quartic
public import GITheory.Bound.Quartic.Scale
public import GIReduce.Table.Question

@[expose] public section

/-!
# Answering a table request by one faithful intersection

The prepared request uses the original group, its single auxiliary
factor and at most d blocks. The finite dialogue retains both the local
charge and the full subtree of its intersection call.
-/

namespace GI.Quartic.Table

open GI.Bound GI.Faithful GI.Tables

variable {d s a b : ℕ} {G : Type} [Group G]
    (solve : ∀ x : Faithful.Input d, Result x.Reply) (e : ℕ)
    (R : Numbered d s G) (q : Question d G)

def question : Result q.Reply :=
  Batch.execute solve q.problem.q (q.problem.plan (addAuxiliary R q.extra) e)

theorem question_correct (correct : ∀ x : Faithful.Input d, x.Good (solve x).answer) :
    q.Good s (question solve e R q).answer := by
  rw [question, Batch.execute_answer]
  exact q.problem.recover_good (addAuxiliary R q.extra) _ (correct _)

theorem question_cost :
    (question solve e R q).tree.cost =
      q.problem.units (addAuxiliary R q.extra) * q.measure R ^ e +
        (solve (q.problem.input (addAuxiliary R q.extra))).tree.cost := by
  rw [question, Batch.execute_cost]
  simp [WreathRequest.plan, Query.totalCost, Query.localCost, Query.requests, Question.measure]

def questionPrice (a b e : ℕ) : Monomial := Monomial.plus ⟨0, 5 + e⟩ ⟨a, 2 * b⟩

theorem question_fee {fee : ℕ}
    (price : fee ≤ QuarticBudget 1 a b (q.problem.input (addAuxiliary R q.extra)).degree d) :
    q.problem.units (addAuxiliary R q.extra) * q.measure R ^ e + fee ≤
      (questionPrice a b e).eval (workScale d) (q.measure R) := by
  let B := addAuxiliary R q.extra
  have hN : 2 ≤ q.measure R := (by decide : 2 ≤ 16).trans (q.problem.min_measure B)
  apply le_trans _ (Monomial.plus_eval _ _ (work_pos d) hN)
  apply Nat.add_le_add
  · change _ ≤ workScale d ^ 0 * q.measure R ^ (5 + e)
    rw [Nat.pow_zero, Nat.one_mul, Nat.pow_add]
    exact Nat.mul_le_mul_right _ (q.problem.units_bound B)
  · rw [QuarticBudget, Nat.one_mul, Nat.mul_comm a, Nat.pow_mul] at price
    apply le_trans price
    change _ ≤ workScale d ^ a * q.measure R ^ (2 * b)
    rw [Nat.pow_mul (q.measure R)]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (q.problem.degree_le B) _)

theorem question_price
    (price : ∀ x, (solve x).tree.cost ≤ QuarticBudget 1 a b x.degree d) :
    (question solve e R q).tree.cost ≤ (questionPrice a b e).eval (workScale d) (q.measure R) := by
  rw [question_cost]
  exact question_fee e R q (price _)

end GI.Quartic.Table
