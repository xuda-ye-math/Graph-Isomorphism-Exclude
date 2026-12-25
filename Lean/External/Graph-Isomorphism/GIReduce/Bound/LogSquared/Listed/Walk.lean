module

public import GIReduce.Bound.LogSquared.Listed.Step

@[expose] public section

/-!
# Propagating a terminal answer along the entire chain

The count records binary string calls only. The planning probes and
the local cost of each lift are charged separately.
-/

set_option autoImplicit false
namespace GI.LogSquared.Listed
open GI.Faithful GI.Faithful.Layer GI.FiniteAlgebra.Transport
variable {d cap : ℕ} (t : TopQuestion d) (K : Cyclic.Block)


variable (hq : t.q ≤ cap)
include hq in
def walk : {B : Slice t.J} → (P : Plan cap B) → t.AtSlice P.last → t.AtSlice B
  | _, .done _ _, z => z
  | _, .stop _ _ _, z => z
  | _, .step B u hw next, z =>
    descend t K B u.upper u.strict.le hq hw (walk next z)

variable {B : Slice t.J} (P : Plan cap B) (z : t.AtSlice P.last)

theorem walk_visits :
    (walk t K hq P z).data.visits ≤ z.data.visits + P.levels := by
  induction P with
  | done => exact Nat.le_add_right _ _
  | stop => exact Nat.le_add_right _ _
  | step B s _ next ih =>
    rw [walk,Plan.levels,← Nat.add_assoc]
    exact (descend_visits _ _ _ _ _ _ _ _).trans (Nat.add_le_add_right (ih z) _)

theorem walk_length (h : ∀ a, z.data.answer = some a → a.generators.length ≤ t.measure^108)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (walk t K hq P z).data.answer = some a) : a.generators.length ≤ t.measure^108 := by
  cases P with
  | done => exact h _ ha
  | stop => exact h _ ha
  | step B s _ next =>
    refine (descend_short t K B s.upper s.strict.le hq _ (walk t K hq next z) ha).trans ?_
    exact (Nat.pow_le_pow_left (by omega : t.points + t.points ≤ 4*t.points) 2).trans t.step_cap

variable (R : t.Route cap)

def unwind {r : (t.terminal R).Reply} (h : (t.terminal R).Exact r) :=
  walk t K hq R (t.initial R.last R.ascending h)

theorem unwind_visits {r : (t.terminal R).Reply} (h : (t.terminal R).Exact r) :
    (unwind t K hq R h).data.visits ≤ R.levels := by
  have he := walk_visits t K hq R (t.initial R.last R.ascending h)
  rwa [show (t.initial R.last R.ascending h).data.visits = 0 from rfl,Nat.zero_add] at he

theorem unwind_length {r : (t.terminal R).Reply} (h : (t.terminal R).Good r)
    {a : GeneratorCoset (t.Source × t.Source)}
    (ha : (unwind t K hq R h.1).data.answer = some a) : a.generators.length ≤ t.measure^108 :=
  walk_length t K hq R (t.initial R.last R.ascending h.1)
    (fun _ => t.initial_length R.last R.ascending h) ha

theorem unwind_good {r : (t.terminal R).Reply} (h : (t.terminal R).Exact r) :
    t.Good (t.finishPairs (unwind t K hq R h).data) := (unwind t K hq R h).finish

end GI.LogSquared.Listed
