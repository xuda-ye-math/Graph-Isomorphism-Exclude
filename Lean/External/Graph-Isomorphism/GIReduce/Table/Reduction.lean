module

public import GIReduce.Table.StringSize

@[expose] public section

/-!
# Conditional closure of T2 over one faithful base

The table reduction is a finite adaptive algorithm ending in short wreath
questions. Its local work, number of questions and maximum question length
are all priced at P. Only the solver for those questions uses the larger
work scale. Costs include each repeated occurrence.
-/

namespace GI.Tables

open GI.Faithful GI.Bound

structure Rates where
  localPrice : Prices
  auxiliary : Monomial
  operation : ℕ

namespace Rates

variable (r : Rates) {G : Type} [Group G] {d s : ℕ}

abbrev Request (R : Numbered d s G) (t : Input G) :=
  {q : Question d G // q.Allowed r.auxiliary (t.measure R)}

def limits (sc : Scales) (N : ℕ) : Query.Limits :=
  ⟨r.localPrice.work.eval sc.P N, r.localPrice.calls.eval sc.P N,
    r.localPrice.bits.eval sc.P N⟩

def mixed : Prices := {r.localPrice with work := r.localPrice.work.asWork}

def tableWork (p : Parameters) :=
  r.mixed.work.plus (r.mixed.calls.asWork.product
    ((shortWork p r.operation).substitute r.mixed.bits.asWork))

end Rates

/-- A structural T2 algorithm never receives a table-solving subroutine.
It may ask short intersection questions, always on this same base G. -/
structure Reduction (r : Rates) (d : ℕ) where
  expand {G : Type} [Group G] {s : ℕ} (R : Numbered d s G) (t : Input G) :
    Query (fun q : r.Request R t => q.val.Reply) (Answer G)

namespace Reduction

variable {r : Rates} {d : ℕ} (T : Reduction r d)

def Correct : Prop :=
  ∀ {G : Type} [Group G] {s : ℕ} (R : Numbered d s G) (t : Input G)
    (f : ∀ q : r.Request R t, q.val.Reply),
    (∀ q ∈ (T.expand R t).requests f, q.val.Good s (f q)) →
      t.Good s ((T.expand R t).run f)

def Priced : Prop :=
  ∀ {G : Type} [Group G] {s : ℕ} (R : Numbered d s G) (t : Input G)
    (f : ∀ q : r.Request R t, q.val.Reply),
    Query.Within (fun q => q.val.measure R) f (T.expand R t)
      (r.limits (Scales.mk d) (t.measure R))

variable {p : Parameters} (S : Services p d)
    {G : Type} [Group G] {s : ℕ} (R : Numbered d s G) (t : Input G)

def solve : Result (Answer G) :=
  Batch.execute (fun q : r.Request R t => q.val.solve R S r.operation) t.rows (T.expand R t)

theorem solve_correct (ht : T.Correct) (hc : S.Correct) : t.Good s (T.solve S R t).answer := by
  rw [solve, Batch.execute_answer]
  apply ht
  exact fun q _ => q.val.solve_correct R S r.operation hc

theorem mixed (hd : 5 ≤ d) (ht : T.Priced) (f : ∀ q : r.Request R t, q.val.Reply) :
    Query.Within (fun q => q.val.measure R) f (T.expand R t)
      (r.mixed.limits (Scales.mk d) (t.measure R)) := by
  have h := ht R t f
  exact ⟨le_trans h.1 (r.localPrice.work.work_eval (sc := ⟨d⟩) (by change 2 ≤ d; omega) _), h.2⟩

theorem solve_cost (hd : 5 ≤ d) (ht : T.Priced) (hc : S.Correct) (hp : S.Priced) :
    (T.solve S R t).tree.cost ≤ (r.tableWork p).eval (Scales.mk d).F (t.measure R) := by
  rw [solve, Batch.execute_cost]
  exact Prices.total_work (show 2 ≤ d by omega) (le_trans (by decide) (t.min_measure R))
    (T.mixed R t hd ht _) _ (shortWork p r.operation)
    fun q _ => q.val.solve_cost R S r.operation hd hc hp

end Reduction

end GI.Tables
