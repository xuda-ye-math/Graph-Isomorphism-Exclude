module

public import GIReduce.Bound.Quartic.Cyclic.Projection
public import GIReduce.Bound.Quartic.Exact.Services

@[expose] public section

/-!
# Charged intersection from an exact solver and ordinary projections

The ordered trace records one intermediate request for every short
question in the first solver invocation. The second invocation carries
the original short packets. The final cost exponents depend only on the
fixed structural rules and local prices.
-/

namespace GI.Quartic.Exact

open GI.Bound GI.Faithful GI.Faithful.Ordinary

variable {d : ℕ} {c : Rules} (hd : 5 ≤ d) (A : Ordinary.Exact.Solver c d)
    (e : ℕ) (layers : Monomial)

section

variable {x : Faithful.Input d} (t : Terminal x cutMonomial) (hs : 1 ≤ x.degree)
    (f : ∀ j : First (parameters c e layers) x, j.val.Reply)

theorem perform_requests :
    (perform hd A e layers t hs).requests f =
      ((A.expand _ t.frame (cut_exact t)).requests
        (Query.induced (convert hd e layers t hs) f)).map (asFirst hd e layers t hs) := by
  simp only [perform, Query.requests, Query.requests_bind, List.append_nil, firstBody,
    Query.requests_substitute, convert, ← List.map_eq_flatMap]

theorem perform_cost :
    (perform hd A e layers t hs).localCost f =
      t.conversionFee e + (A.expand _ t.frame (cut_exact t)).totalCost
        (Query.induced (convert hd e layers t hs) f) (fun z => z.val.conversionFee e) := by
  simp only [perform, Query.localCost, Query.localCost_bind, Nat.add_zero, firstBody,
    Query.localCost_substitute, convert, Query.totalCost]

end

theorem whole_requests (j : Internal d)
    (f : ∀ r : Request (parameters c e layers) j, r.val.Reply) :
    ((wholeTop hd A e layers).expand j).requests f =
      ((A.expand j (whole j) (whole_exact j)).requests
        (fun z => f (asSecond hd e layers j z))).map (asSecond hd e layers j) :=
  Query.reindex_requests _ _ _

theorem whole_cost (j : Internal d)
    (f : ∀ r : Request (parameters c e layers) j, r.val.Reply) :
    ((wholeTop hd A e layers).expand j).localCost f =
      (A.expand j (whole j) (whole_exact j)).localCost
        (fun z => f (asSecond hd e layers j z)) :=
  Query.reindex_cost _ _ _

/-- Select a terminal split and solve both invocations of the same
exact solver. The projection hypothesis concerns only the residual
ordinary instance with an empty list of cyclic generators. -/
theorem intersection (c : Rules) (a : Monomial) (operation cyclic direct : ℕ) :
    let p := parameters c operation (Cyclic.price cyclic a)
    ∃ i j : ℕ, ∀ (d : ℕ) (hd : 5 ≤ d) (pick : Choose d)
      (A : Ordinary.Exact.Solver c d) (B : OrdinaryProjection d c.index) (hb : B.Correct),
      A.Correct → Priced A → OrdinaryPriced B a → ∀ x : Faithful.Input d,
        let S := services hd pick A operation (Cyclic.price cyclic a) (Cyclic.projection B hb cyclic)
        let r := S.solve hd direct x
        x.Good r.answer ∧ (r.answer = none ↔ ¬ ∃ g, g ∈ x.quotientTarget) ∧
        r.tree.degree = x.degree ∧
        r.tree.Branches (requestScale d) p.price.calls.param p.price.calls.size ∧
        r.tree.cost ≤ QuarticBudget 1 i j x.degree d := by
  intro p
  refine ⟨power p direct, p.b, ?_⟩
  intro d hd pick A B hb ha hpa hpb x
  let P := Cyclic.projection B hb cyclic
  let S := services hd pick A operation (Cyclic.price cyclic a) P
  have hs : S.Correct := correct hd pick A _ _ P ha (Cyclic.correct B hb cyclic)
  have hp : S.Priced := priced hd pick A _ _ P hpa (Cyclic.priced hd B hb cyclic hpb)
  have hx := S.correct hd direct hs x
  exact ⟨hx, x.none_iff _ hx, (((S.passes hd).expansion hd).driver direct hd).degree_eq x,
    S.branches hd direct hs.projection hp x, S.cost hd direct hs.projection hp x⟩

end GI.Quartic.Exact
