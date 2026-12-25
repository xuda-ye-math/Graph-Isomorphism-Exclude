module

public import Isomorphism.Quartic.Graph.Table
public import GIReduce.Table.First.Calls

@[expose] public section

/-!
# Charging the compact first-coordinate dialogue

For a valid graph packet the first coordinate already acts faithfully.
Use it as the table base and return at most its degree squared in paired
generators. The charge theorem allows arbitrary faithful replies.
-/

namespace GI.Quartic.Table

open GI.Bound GI.Faithful GI.Tables

variable {d a b : ℕ} {r : Rates} {p : Prices} (T : Reduction r d)
    (w : Graph.Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    (g : ∀ x : Faithful.Input d, x.Reply) (fee : Faithful.Input d → ℕ)

/-- The answer order may vary. Each listed element still lies in the original subgroup. -/
theorem first_correct (ht : T.Correct) (hg : ∀ x : Faithful.Input d, x.Good (g x))
    {xs : w.Items} (perm : xs.Perm (w.ambient ((w.firstPlan h hf T).run g))) :
    listGroup xs = w.answer ∧ xs.length ≤ w.p * w.p ∧ ∀ y ∈ xs, y ∈ listGroup w.body.1 := by
  obtain ⟨he, hl⟩ := w.firstTrace_correct h hf T ht (w.firstPlan_trace h hf T g hg perm)
  refine ⟨he, hl, ?_⟩
  intro y hy
  obtain ⟨z, _, rfl⟩ := List.mem_map.mp (perm.mem_iff.mp hy)
  exact z.property

theorem first_question_fee (price : ∀ x, fee x ≤ QuarticBudget 1 a b x.degree d)
    (q : w.FirstTask h hf r) :
    (w.firstResolve h hf r q).totalCost g fee ≤
      (questionPrice a b r.operation).eval (workScale d) (q.val.measure (w.firstBase h hf)) := by
  simp only [Graph.Payload.firstResolve, WreathRequest.plan, Query.totalCost,
    Query.localCost, Query.requests, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero]
  exact question_fee r.operation (w.firstBase h hf) q.val (price _)

theorem first_price (ht : Metered T p)
    (price : ∀ x, fee x ≤ QuarticBudget 1 a b x.degree d) :
    (w.firstPlan h hf T).totalCost g fee ≤ (tablePrice p a b r.operation).eval (workScale d)
      ((w.firstTable h hf).measure (w.firstBase h hf)) := by
  rw [Graph.Payload.firstPlan, Query.totalCost_substitute]
  exact total_work (le_trans (by decide) ((w.firstTable h hf).min_measure (w.firstBase h hf)))
    (ht (w.firstBase h hf) (w.firstTable h hf) _) _ (questionPrice a b r.operation)
    (fun q _ => first_question_fee w h hf g fee price q)

theorem first_budget (ht : Metered T p)
    (price : ∀ x, fee x ≤ QuarticBudget 1 a b x.degree d) :
    let m := tablePrice p a b r.operation
    (w.firstPlan h hf T).totalCost g fee ≤
      QuarticBudget 1 m.param (4 * 14 * m.size) w.encode.length d := by
  intro m
  apply le_trans (first_price T w h hf g fee ht price)
  rw [QuarticBudget, Nat.one_mul, Nat.mul_comm m.param, Nat.pow_mul,
    Nat.pow_mul (w.encode.length + 2), Nat.pow_mul (w.encode.length + 2)]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    ((w.first_size h hf).trans (Nat.pow_le_pow_left w.raw_size _)) _)

end GI.Quartic.Table
