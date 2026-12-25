module

public import GIReduce.Table.Fixed.Merge.Aligned
public import GIReduce.Table.Label.FrontierPrice

@[expose] public section

/-!
# Subset recurrence on the points of an aligned cluster

For a natural cluster no list of its internal permutations is needed.
Run the same target-subset algorithm in its source stabilizer, passing
all the single-block requests through the nested embedding.
-/

namespace GI.Tables.Fixed.Aligned

open GI.Faithful GI.Tables.Label

variable {G H : Type} [Group G] [Group H] {s d : ℕ}
    {R : Numbered d s G} (S : Scope R H) (r : Rates) (t : Tables.Input G) (hd : 1 ≤ d)
    (x : Aligned H)

def setup (s : ℕ) := (x.m + 1) * (2 * s ^ 2 + 1) + (x.degree + 1) ^ 2 * (s ^ 2 + 1)

def subsets : Cmd R r t (Answer H) :=
  .charge (x.setup s * t.measure R ^ r.operation)
    ((Frontier.solve (x.nested S) r t hd (x.restricted S)).bind fun z => .done (x.restore S z))

variable (f : Replies R r t)

theorem subsets_exact (hc : Compatible x.source (entries x.c)) (h : Valid f (x.subsets S r t hd)) :
    Exact ((x.subsets S r t hd).run f) x.solutions := by
  rw [Valid, subsets, Query.requests, Query.requests_bind, Query.requests, List.append_nil] at h
  rw [subsets, Query.run, Query.run_bind, Query.run]
  exact x.restore_exact S hc (Frontier.solve_exact _ _ _ _ _ _ _ (x.compatible S hc) h)

theorem subsets_small : Compact s ((x.subsets S r t hd).run f) := by
  rw [subsets, Query.run, Query.run_bind, Query.run]
  exact x.restore_small S (Frontier.solve_small _ _ _ _ _ _)

theorem subsets_within (hc : SmallCells s x.c) :
    let b := Frontier.limits (t.measure R) r.operation x.degree s
    Query.Within (fun q => q.val.measure R) f (x.subsets S r t hd)
      ⟨x.setup s * t.measure R ^ r.operation + b.work, b.calls, b.bits⟩ := by
  apply Charges.charge
  rw [Query.Within, Query.localCost_bind, Query.localCost, Nat.add_zero, Query.requests_bind,
    Query.requests, List.append_nil]
  exact Frontier.solve_within _ _ _ _ _ f (x.restricted_small S hc)

end GI.Tables.Fixed.Aligned
