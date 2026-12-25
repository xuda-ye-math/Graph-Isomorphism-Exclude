module

public import Isomorphism.Quartic.Graph.Question
public import GIReduce.Table.Reduction
public import GIReduce.Bound.Quartic.Driver.Prices

@[expose] public section

/-!
# The adaptive table dialogue at the two quartic scales

Structural computation may use the full work scale. Both request
multiplicity and the length of each request use the smaller scale.
The price hypothesis holds even for arbitrary replies.
-/

namespace GI.Quartic.Table

open GI.Bound GI.Faithful GI.Tables

variable {d s a b : ℕ} {G : Type} [Group G] {r : Rates} {p : Prices}
    (T : Reduction r d)

def Metered (p : Prices) : Prop :=
  ∀ {G : Type} [Group G] {s : ℕ} (R : Numbered d s G) (t : Tables.Input G)
    (f : ∀ q : r.Request R t, q.val.Reply),
    Query.Within (fun q => q.val.measure R) f (T.expand R t) (limits p d (t.measure R))

/-- A structural routine may use rates depending on d if their evaluated
limits have a single uniform majorant. -/
theorem metered_of_rates (priced : T.Priced)
    (bound : ∀ N, 16 ≤ N →
      let l := r.limits (Scales.mk d) N
      l.work ≤ p.work.eval (requestScale d) N ∧
      l.calls ≤ p.calls.eval (requestScale d) N ∧
      l.bits ≤ p.bits.eval (requestScale d) N) :
    Metered T p := by
  intro G _ s R t f
  have h := priced R t f
  obtain ⟨hw, hc, hb⟩ := bound _ (t.min_measure R)
  exact ⟨h.1.trans (hw.trans (p.work.monotone (request_le_work d) le_rfl)),
    h.2.1.trans hc, fun q hq => (h.2.2 q hq).trans hb⟩

variable (solve : ∀ x : Faithful.Input d, Result x.Reply) (e : ℕ)
    (R : Numbered d s G) (t : Tables.Input G)

def execute : Result (Tables.Answer G) :=
  Batch.execute (fun q : r.Request R t => question solve e R q.val) t.rows (T.expand R t)

theorem execute_correct (ht : T.Correct)
    (correct : ∀ x : Faithful.Input d, x.Good (solve x).answer) :
    t.Good s (execute T solve e R t).answer := by
  rw [execute, Batch.execute_answer]
  apply ht
  exact fun q _ => question_correct solve e R q.val correct

theorem execute_cost :
    (execute T solve e R t).tree.cost =
      (T.expand R t).totalCost (fun q : r.Request R t => (question solve e R q.val).answer)
        (fun q : r.Request R t => (question solve e R q.val).tree.cost) := by
  rw [execute, Batch.execute_cost]

def tablePrice (p : Prices) (a b e : ℕ) : Monomial :=
  p.work.plus (p.calls.asWork.product ((questionPrice a b e).substitute p.bits.asWork))

theorem execute_price (ht : Metered T p)
    (price : ∀ x, (solve x).tree.cost ≤ QuarticBudget 1 a b x.degree d) :
    (execute T solve e R t).tree.cost ≤ (tablePrice p a b e).eval (workScale d) (t.measure R) := by
  rw [execute_cost]
  exact total_work (le_trans (by decide) (t.min_measure R)) (ht R t _) _
    (questionPrice a b e) (fun q _ => question_price solve e R q.val price)

end GI.Quartic.Table
