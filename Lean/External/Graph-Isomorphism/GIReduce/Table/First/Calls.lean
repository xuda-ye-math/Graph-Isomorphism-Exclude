module

public import GIReduce.Table.First.Trace

@[expose] public section

/-!
# Exposing each compact faithful call in a graph table run

Substituting the short wreath plans leaves only intersections on
compressed permutation covers with trivial denominator. The charges
are unchanged. The table caller retains the work of preparing each
intersection and lifting its returned generators.
-/

namespace GI.Graph.Payload

open GI.Faithful GI.Tables GI.Bound

variable {d : ℕ} (w : Payload) (h : GammaHat d w.baseGroup) (hf : w.FaithfulFirst)
    {r : Rates} {p : Parameters} (T : Reduction r d) (S : Services p d)

abbrev FirstTask (r : Rates) := r.Request (w.firstBase h hf) (w.firstTable h hf)

def firstResolve (r : Rates) (q : w.FirstTask h hf r) :
    Query (fun x : Faithful.Input d => x.Reply) q.val.Reply :=
  q.val.problem.plan (addAuxiliary (w.firstBase h hf) q.val.extra) r.operation

def firstPlan : Query (fun x : Faithful.Input d => x.Reply) (Tables.Answer w.baseGroup) :=
  (T.expand (w.firstBase h hf) (w.firstTable h hf)).substitute (w.firstResolve h hf r)

variable (g : ∀ x : Faithful.Input d, x.Reply)

def inducedFirst (r : Rates) : w.FirstReplies h hf r :=
  Query.induced (w.firstResolve h hf r) g

theorem firstPlan_trace (hg : ∀ x : Faithful.Input d, x.Good (g x)) {xs : w.Items}
    (perm : xs.Perm (w.ambient ((w.firstPlan h hf T).run g))) :
    w.FirstTrace h hf T (w.inducedFirst h hf g r) xs := by
  refine ⟨fun q _ => ?_, ?_⟩
  · exact q.val.problem.recover_good (addAuxiliary (w.firstBase h hf) q.val.extra) _ (hg _)
  · rw [firstPlan, Query.run_substitute] at perm
    exact perm

theorem firstResolve_charge (q : w.FirstTask h hf r) :
    (w.firstResolve h hf r q).totalCost g (fun x => (S.solve x).tree.cost) =
      (q.val.solve (w.firstBase h hf) S r.operation).tree.cost := by
  rw [Question.solve, WreathRequest.solve_cost_eq]
  simp [firstResolve, WreathRequest.plan, Query.totalCost, Query.localCost, Query.requests]

theorem firstPlan_charge :
    (w.firstPlan h hf T).totalCost g (fun x => (S.solve x).tree.cost) =
      w.firstCharge h hf T S (w.inducedFirst h hf g r) := by
  rw [firstPlan, Query.totalCost_substitute]
  have he := funext (w.firstResolve_charge h hf (r := r) S g)
  rw [he]
  rfl

theorem firstResolve_degree (q : w.FirstTask h hf r) :
    (((w.firstResolve h hf r q).requests g).map (fun x => x.degree + 1)).sum ≤
      (w.firstResolve h hf r q).localCost g := by
  let R := addAuxiliary (w.firstBase h hf) q.val.extra
  let a := q.val.problem
  have hv := a.min_measure R
  have hn := Nat.le_self_pow (by decide : 2 ≠ 0) (a.input R).degree
  simp only [firstResolve, WreathRequest.plan, Query.requests, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, Query.localCost, Nat.add_zero]
  apply le_trans _ (Nat.le_mul_of_pos_right (a.units R)
    (Nat.pow_pos (show 0 < a.measure R by omega) (n := r.operation)))
  change (a.input R).degree + 1 ≤ a.units R
  rw [WreathRequest.units]
  omega

theorem firstPlan_degree :
    (((w.firstPlan h hf T).requests g).map (fun x => x.degree + 1)).sum ≤
      (w.firstPlan h hf T).localCost g := by
  rw [firstPlan, Query.requests_substitute, Query.localCost_substitute]
  apply le_trans _ (Nat.le_add_left _ _)
  generalize (T.expand (w.firstBase h hf) (w.firstTable h hf)).requests
    (Query.induced (w.firstResolve h hf r) g) = qs
  induction qs with
  | nil => simp
  | cons q qs ih =>
    rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (w.firstResolve_degree h hf g q) ih

end GI.Graph.Payload
