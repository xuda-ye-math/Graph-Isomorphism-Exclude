module

public import GIReduce.Bound.Faithful

@[expose] public section

/-!
# Arbitrary permutation quotients

One trivial-top pass suffices. Every proposed faithful instance is now
solved at its own degree. The outer denominator never enters a recursive
call. The caller receives the exact lifted solution and can project it to
the quotient without choosing a new representative.
-/

namespace GI.Faithful

open GI.Bound

namespace Batch

universe u v w

variable {Q : Type u} {Reply : Q → Type v} {α : Type w}
    (solve : ∀ q, Result (Reply q)) (s : ℕ) (program : Query Reply α)

def execute : Result α := (collect solve program).finish s

theorem execute_answer :
    (execute solve s program).answer = program.run (fun q => (solve q).answer) := by
  rw [execute, collect_spec]
  rfl

theorem execute_cost :
    (execute solve s program).tree.cost =
      program.totalCost (fun q => (solve q).answer) (fun q => (solve q).tree.cost) := by
  rw [execute, finish_cost, collect_spec, Query.totalCost]
  simp only [List.map_map]
  rfl

end Batch

theorem Internal.degree_plus_two {d : ℕ} (x : Internal d) :
    x.degree + 2 ≤ x.measure := by
  simp only [Internal.measure, Payload.encode, List.length_append, Codec.nat_length, Internal.payload]
  omega

theorem budget_eq_eval (a b n d : ℕ) :
    Budget 1 a b n d = Monomial.eval ⟨a, b⟩ (Scales.mk d).F (n + 2) := by
  simp only [Budget, Monomial.eval, Scales.F, Nat.one_mul]
  rw [Nat.mul_assoc a, Nat.mul_comm a, Nat.pow_mul]

namespace Parameters

def faithfulWork (p : Parameters) : Monomial := ⟨p.a, p.b⟩

def quotientWork (p : Parameters) : Monomial :=
  p.secondPrice.work.plus
    (p.secondPrice.calls.asWork.product (p.faithfulWork.substitute p.secondPrice.bits.asWork))

end Parameters

namespace Services

variable {p : Parameters} {d : ℕ} (S : Services p d)

theorem cost_measure (hd : 5 ≤ d) (h : S.Correct) (hp : S.Priced) (x : Input d) :
    (S.solve x).tree.cost ≤ p.faithfulWork.eval (Scales.mk d).F x.measure := by
  have hc := S.cost hd h hp x
  rw [budget_eq_eval] at hc
  exact le_trans hc (p.faithfulWork.mono_size _ x.degree_plus_two)

def quotient (j : Internal d) : Result j.Reply :=
  Batch.execute (fun y : p.Second j => S.solve y.val) j.degree
    (S.ordinary.reduction S.projection j)

theorem quotient_correct (h : S.Correct) (j : Internal d) : j.Good (S.quotient j).answer := by
  rw [quotient, Batch.execute_answer]
  apply S.ordinary.correct S.projection _ _ h.ordinary h.projection
  exact fun y _ => S.correct h y.val

theorem quotient_cost (hd : 5 ≤ d) (h : S.Correct) (hp : S.Priced) (j : Internal d) :
    (S.quotient j).tree.cost ≤ p.quotientWork.eval (Scales.mk d).F j.measure := by
  rw [quotient, Batch.execute_cost]
  exact Prices.total_work (show 2 ≤ d by omega) (le_trans (by decide) j.min_measure)
    (S.ordinary.priced S.projection j _ hd hp.ordinary h.projection hp.projection)
    _ p.faithfulWork fun y _ => S.cost_measure hd h hp y.val

theorem quotient_budget (hd : 5 ≤ d) (h : S.Correct) (hp : S.Priced) (j : Internal d) :
    (S.quotient j).tree.cost ≤
      Budget 1 p.quotientWork.param p.quotientWork.size j.measure d := by
  rw [budget_eq_eval]
  exact le_trans (S.quotient_cost hd h hp j)
    (p.quotientWork.mono_size _ (Nat.le_add_right _ _))

end Services

end GI.Faithful

namespace GI

open GI.Faithful

theorem quotient_of_pass (p : Parameters) (services : ∀ d, 5 ≤ d → Services p d)
    (correct : ∀ d hd, (services d hd).Correct)
    (priced : ∀ d hd, (services d hd).Priced) :
    ∃ a b : ℕ, ∀ (d : ℕ) (hd : 5 ≤ d) (j : Internal d),
      let r := (services d hd).quotient j
      j.Good r.answer ∧
      (GeneratorCoset.interpret (r.answer.map (GeneratorCoset.project j.cover.project))).solutions =
        j.quotientTarget ∧
      (r.answer = none ↔ ¬ ∃ g, g ∈ j.quotientTarget) ∧
      (j.encodeReply r.answer).length ≤ (j.degree + 2) ^ 5 ∧
      r.tree.cost ≤ Budget 1 a b j.measure d := by
  refine ⟨p.quotientWork.param, p.quotientWork.size, ?_⟩
  intro d hd j
  let S := services d hd
  have h := S.quotient_correct (correct d hd) j
  exact ⟨h, j.project_reply _ h, j.none_iff _ h, j.reply_size _ h,
    S.quotient_budget hd (correct d hd) (priced d hd) j⟩

end GI
