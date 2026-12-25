module

public import Isomorphism.Quartic.Graph.Fixed
public import GIReduce.Table.Quartic.Ordinary
public import GIReduce.Table.Quartic.Reserve

@[expose] public section

/-!
# Exact traversal of one prepared stabilizer table

This is the computation between radical preparation and restoration of
the original coordinates. Its reply is already compact. For arbitrary
answers, every request is a single ordinary pair and local
work, number of requests and each request size fit the uniform scale separately.
-/

namespace GI.Quartic.Table

open GI.Tables GI.Tables.Fixed GI.Tables.Fixed.Quartic GI.Faithful

variable {G : Type} [Group G] {d s : ℕ} {R : Numbered d s G} {t : Tables.Input G}
    (r : Rates) (hd : 5 ≤ d) (x : Residual R t 10)

def visit : Cmd R (callerRates r) t (Tables.Answer x.acting) :=
  Power.resize R (innerRates r d) t 13 (Power.size R t 13)
    (traverse r hd x (prepare r (task x).image))

theorem visit_expand :
    (primitive r d hd).expand R t x =
      .charge (setup r x (prepare r (task x).image))
        ((visit r hd x).bind fun z => .done (x.restore z)) := rfl

variable (f : Replies R (callerRates r) t)

theorem visit_compact : Compact s ((visit r hd x).run f) := by
  let P := prepare r (task x).image
  let g := Power.induced R (innerRates r d) t 13 (Power.size R t 13) f
  have hv := Power.resize_run R (innerRates r d) t 13 (Power.size R t 13) (traverse r hd x P) f
  apply Eq.mpr (congrArg (Compact s) hv)
  exact assemble_compact (x := (task x).image) (task x).projection (Power.scope x.scope t 13)
    (baseRates r d) t hd P.z P.path g x.action (task x).low_eq.le x.restricted

theorem visit_restore :
    x.restore ((visit r hd x).run f) = ((primitive r d hd).expand R t x).run f := by
  rw [visit_expand, Query.run, Query.run_bind, Query.run]

theorem visit_requests :
    (visit r hd x).requests f = ((primitive r d hd).expand R t x).requests f := by
  rw [visit_expand, Query.requests, Query.requests_bind, Query.requests, List.append_nil]

theorem visit_cost :
    (visit r hd x).localCost f ≤ ((primitive r d hd).expand R t x).localCost f := by
  rw [visit_expand, Query.localCost, Query.localCost_bind, Query.localCost, Nat.add_zero]
  exact Nat.le_add_left _ _

theorem visit_pairs : OnlyPairs (visit r hd x) := by
  intro g q hq
  rw [visit_requests] at hq
  exact expand_pairs r hd x g q hq

theorem visit_scale : requestScale d ≤ ((primitive r d hd).expand R t x).localCost f :=
  request_le_expand r hd x f

theorem visit_within (hc : SmallCells s x.c) :
    let W := (priceScale r).eval (requestScale d) (t.measure R)
    Query.Within (fun q => q.val.measure R) f (visit r hd x) ⟨W, W, W⟩ := by
  intro W
  obtain ⟨hw, hn, hb⟩ := expand_within r hd x f hc
  have bound := scale_bound r hd (t.measure R)
  refine ⟨(visit_cost r hd x f).trans (hw.trans
    ((PrimitiveCost.work R t (finalRates r d) 10).trans bound)), ?_, ?_⟩
  · rw [visit_requests]
    exact hn.trans ((PrimitiveCost.calls R t (finalRates r d) 10).trans bound)
  intro q hq
  rw [visit_requests] at hq
  exact (hb q hq).trans ((PrimitiveCost.bits R t (finalRates r d) 10).trans bound)

end GI.Quartic.Table
