module

public import GIReduce.Bound.Solvable.Step
public import GIReduce.Bound.Layers.Ledger

@[expose] public section

/-!
# One backward traversal from the terminal answer

The terminal answer is lifted once. Each comparison then adds at
most the single-exponential number of visits for its own position
bisection. The dimension and local degree of subsequent calls use
the original packet throughout.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer

variable {d N cap rate : ℕ} (t : TopQuestion d) (L : t.Leaves rate)

def traverse : {B : Slice t.J} → (P : LinearPlan cap B) →
    t.Profile rate P.last → t.Profile rate B
  | _, .done _ _, z => z
  | _, .stop _ _ _ _, z => z
  | _, .step B s m next, z => Profile.descend L B (traverse next z) s.strict.le m

variable {B : Slice t.J} (P : LinearPlan cap B) (z : t.Profile rate P.last)

theorem traverse_visits :
    (t.traverse L P z).result.data.visits ≤ z.result.data.visits + P.levels * 2^(6*t.q) := by
  induction P with
  | done => exact Nat.le_add_right _ _
  | stop => exact Nat.le_add_right _ _
  | step B s _ next ih =>
    rw [traverse,LinearPlan.levels,Nat.succ_mul,← Nat.add_assoc]
    exact (Profile.descend_visits _ _ _ _ _).trans (Nat.add_le_add_right (ih z) _)

theorem traverse_length
    (h : ∀ a, z.result.data.answer = some a → a.generators.length ≤ t.measure^108)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (t.traverse L P z).result.data.answer = some a) : a.generators.length ≤ t.measure^108 := by
  cases P with
  | done => exact h _ ha
  | stop => exact h _ ha
  | step B s m next =>
    exact (Profile.descend_length L B (t.traverse L next z) s.strict.le m ha).trans t.step_cap

def chain (N : ℕ) : LinearPlan (allowance d N) (Slice.start t.J) := LinearPlan.build _ _

abbrev quotientTask (N : ℕ) := t.segment (t.chain N).last (t.chain N).ascending

variable {r : (t.quotientTask N).Reply} (hr : (t.quotientTask N).Exact r)

def enter (rate : ℕ) : t.Profile rate (t.chain N).last :=
  ⟨t.initial _ _ hr,fun _ => 0,Nat.zero_le _⟩

def returnFrom := t.traverse L (t.chain N) (t.enter hr rate)

theorem return_visits : (t.returnFrom L hr).result.data.visits ≤
    (t.chain N).levels * 2^(6*t.q) := by
  have h := t.traverse_visits L (t.chain N) (t.enter hr rate)
  rwa [show (t.enter hr rate).result.data.visits = 0 from rfl,Nat.zero_add] at h

theorem return_dialogue : (t.returnFrom L hr).audit () ≤
    (t.chain N).levels * 2^(6*t.q) * rate :=
  (t.returnFrom L hr).billed.trans (Nat.mul_le_mul_right _ (t.return_visits L hr))

theorem return_length (h : (t.quotientTask N).Good r)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (t.returnFrom L h.1).result.data.answer = some a) : a.generators.length ≤ t.measure^108 :=
  t.traverse_length L (t.chain N) (t.enter h.1 rate)
    (fun _ => t.initial_length _ _ h) ha

theorem return_good : t.Good (t.finishPairs (t.returnFrom L hr).result.data) :=
  (t.returnFrom L hr).result.finish

end GI.Faithful.TopQuestion
