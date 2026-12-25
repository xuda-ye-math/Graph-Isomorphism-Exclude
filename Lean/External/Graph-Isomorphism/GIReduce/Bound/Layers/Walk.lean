module

public import GIReduce.Bound.Layers.Step

@[expose] public section

/-!
# Running the affordable layers backwards

Recover paired lifts from the terminal quotient and impose each
kernel equality. The chain contributes only additively to visits.
-/

namespace GI.Faithful.TopQuestion

open GI.Faithful.Layer

variable {d cap : ℕ} (t : TopQuestion d)

def walk : {B : Slice t.J} → (P : Plan cap B) → t.AtSlice P.last → t.AtSlice B
  | _, .done _ _, z => z
  | _, .stop _ _ _, z => z
  | _, .step B s _ next, z => AtSlice.step B s.strict.le (walk next z)

variable {B : Slice t.J} (P : Plan cap B) (z : t.AtSlice P.last)

theorem walk_visits :
    (t.walk P z).data.visits ≤ z.data.visits + P.levels * 2^(6*t.q) := by
  induction P with
  | done => exact Nat.le_add_right _ _
  | stop => exact Nat.le_add_right _ _
  | step B s _ next ih =>
    rw [walk,Plan.levels,Nat.succ_mul,← Nat.add_assoc]
    exact (AtSlice.step_visits _ _ _).trans (Nat.add_le_add_right (ih z) _)

theorem step_cap : (4*t.points)^2 ≤ t.measure ^ 108 := by
  have h₂ := (by decide : 2 ≤ 16).trans t.min_measure
  have h₄ := (by decide : 4 ≤ 16).trans t.min_measure
  have he := Tables.Size.mul (Tables.Size.one h₄) t.points_bound
  rw [sq]
  exact Tables.Size.up h₂ (Tables.Size.mul he he) (by decide)

theorem walk_length (h : ∀ a, z.data.answer = some a → a.generators.length ≤ t.measure^108)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (t.walk P z).data.answer = some a) : a.generators.length ≤ t.measure^108 := by
  cases P with
  | done => exact h _ ha
  | stop => exact h _ ha
  | step B s _ next =>
    exact (AtSlice.step_length B s.strict.le (t.walk next z) ha).trans t.step_cap

abbrev Route (cap : ℕ) := Plan cap (Slice.start t.J)

variable (R : t.Route cap)

def terminal := t.segment R.last R.ascending

def unwind {r : (t.terminal R).Reply} (h : (t.terminal R).Exact r) :=
  t.walk R (t.initial R.last R.ascending h)

theorem unwind_visits {r : (t.terminal R).Reply} (h : (t.terminal R).Exact r) :
    (t.unwind R h).data.visits ≤ R.levels * 2^(6*t.q) := by
  have he := t.walk_visits R (t.initial R.last R.ascending h)
  rwa [show (t.initial R.last R.ascending h).data.visits = 0 from rfl,Nat.zero_add] at he

theorem unwind_length {r : (t.terminal R).Reply} (h : (t.terminal R).Good r)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (t.unwind R h.1).data.answer = some a) : a.generators.length ≤ t.measure^108 :=
  t.walk_length R (t.initial R.last R.ascending h.1)
    (fun _ => t.initial_length R.last R.ascending h) ha

theorem unwind_good {r : (t.terminal R).Reply} (h : (t.terminal R).Exact r) :
    t.Good (t.finishPairs (t.unwind R h).data) := (t.unwind R h).finish

end GI.Faithful.TopQuestion
