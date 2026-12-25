module

public import Isomorphism.First.Quartic.First.Linear.Engine.Cursor

@[expose] public section

/-!
# The return invariant for any certified profile

A suffix has the same endpoint as the original chain. Its checked
answer therefore gives agreement at exactly the position needed by
the preceding step. This argument uses no certificate on the tape.
-/

namespace GI.Quartic.Large.Linear.Engine.Cursor

open GI.Faithful GI.Faithful.Layer

variable {d cap : ℕ} {t : TopQuestion d} {T : Slice t.J}

theorem suffix_agrees {L B : Slice t.J} (P : Stairs cap T B)
    (he : P.last = L) (z : t.Profile t.affineRate L) {a}
    (ha : (t.carry P z.result.data).answer = some a) : t.agrees B a := by
  subst L
  rw [t.carry_exact P z] at ha
  exact TopQuestion.agree_exact (t.checked P z).result ha

variable (q : Cursor t cap T) (z : t.Profile t.affineRate q.plan.last)

def returning (N n : ℕ) := t.carry (q.seek (N-n)).plan z.result.data

theorem returning_start {N : ℕ} (h : q.plan.levels ≤ N) :
    q.returning z N 0 = z.result.data :=
  (q.finish N h z.result.data).2

theorem returning_end (N : ℕ) :
    q.returning z N N = t.carry q.plan z.result.data := by
  rw [returning,Nat.sub_self,zero]

theorem returning_short (N n : ℕ)
    (h : ∀ a, z.result.data.answer = some a → a.generators.length ≤ t.measure^108) :
    ∀ a, (q.returning z N n).answer = some a → a.generators.length ≤ t.measure^108 :=
  fun _ ha => t.carry_length (q.seek (N-n)).plan z.result.data h ha

theorem ahead {n N : ℕ} (h : n < N) :
    q.seek (N-n) = (q.seek (N-(n+1))).next := by
  rw [show N-n = N-(n+1)+1 by omega, succ]

theorem returning_agrees {N n : ℕ} (h : n < N) {a}
    (ha : (q.returning z N n).answer = some a) :
    t.agrees (q.seek (N-(n+1))).next.here a := by
  rw [← q.ahead h]
  exact suffix_agrees (q.seek (N-n)).plan (q.seek_last _) z ha

theorem returning_step {N n : ℕ} (h : n < N) :
    (q.seek (N-(n+1))).retreat (q.returning z N n) = q.returning z N (n+1) := by
  rw [returning,q.ahead h,rewind]
  rfl

end GI.Quartic.Large.Linear.Engine.Cursor
