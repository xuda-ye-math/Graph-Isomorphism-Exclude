module

public import Isomorphism.First.Quartic.First.Linear.Engine.Basic

@[expose] public section

/-!
# Forward and backward positions on one normal chain

A cursor holds the unused suffix of the plan. A forward step on a
terminal suffix is idle. This permits a fixed bound on the number of
steps without computing the actual number of levels.
-/

namespace GI.Quartic.Large.Linear.Engine

open GI.Faithful GI.Faithful.Layer

structure Cursor {d : ℕ} (t : TopQuestion d) (cap : ℕ) (T : Slice t.J) where
  here : Slice t.J
  plan : Stairs cap T here

namespace Cursor

variable {d cap : ℕ} {t : TopQuestion d} {T : Slice t.J}

def next : Cursor t cap T → Cursor t cap T
  | ⟨_,.step _ w _ p⟩ => ⟨w.upper,p⟩
  | q => q

def retreat : Cursor t cap T → t.Pairs → t.Pairs
  | ⟨_,.step B w m _⟩, z => t.nextPair B w.upper w.strict.le m z
  | _, z => z

variable (q : Cursor t cap T)

theorem last : q.next.plan.last = q.plan.last := by
  rcases q with ⟨B,p⟩
  cases p <;> rfl

theorem rewind (z : t.Pairs) :
    q.retreat (t.carry q.next.plan z) = t.carry q.plan z := by
  rcases q with ⟨B,p⟩
  cases p <;> rfl

theorem progress : q.next = q ∨ q.next.plan.levels < q.plan.levels := by
  rcases q with ⟨B,p⟩
  cases p with
  | done | stop => exact .inl rfl
  | step => exact .inr (Nat.lt_succ_self _)

def seek (n : ℕ) := next^[n] q

theorem zero : q.seek 0 = q := rfl

theorem succ (n : ℕ) : q.seek (n+1) = (q.seek n).next :=
  Function.iterate_succ_apply' ..

theorem seek_last (n : ℕ) : (q.seek n).plan.last = q.plan.last := by
  induction n with
  | zero => rfl
  | succ n ih => rw [succ,last,ih]

theorem finish (n : ℕ) (hn : q.plan.levels ≤ n) (z : t.Pairs) :
    (q.seek n).here = q.plan.last ∧ t.carry (q.seek n).plan z = z := by
  induction n generalizing q with
  | zero =>
    rcases q with ⟨B,p⟩
    cases p <;> simp [Stairs.levels] at hn
  | succ n ih =>
    rw [seek,Function.iterate_succ_apply]
    rcases q with ⟨B,p⟩
    cases p with
    | done | stop =>
      rw [Function.iterate_fixed (by rfl)]
      exact ⟨rfl,rfl⟩
    | step B w m p =>
      exact ih ⟨w.upper,p⟩ (Nat.le_of_succ_le_succ hn)

def Built := ∃ h : q.here.group ≤ T.group, q.plan = Stairs.build cap T q.here h

theorem build_of {q : Cursor t cap T}
    (h : q.plan = Stairs.build cap T q.here (q.plan.ascending.trans q.plan.contained)) :
    q.Built := ⟨_,h⟩

theorem Built.next {q : Cursor t cap T} (hq : q.Built) : q.next.Built := by
  rcases q with ⟨B,p⟩
  have hc := hq
  obtain ⟨h,hp⟩ := hq
  change p = Stairs.build cap T B h at hp
  rw [Stairs.build] at hp
  split at hp
  · rw [show (Cursor.mk (t := t) (cap := cap) B p).next = ⟨B,p⟩ by rw [hp]; rfl]
    exact hc
  · dsimp only at hp
    split at hp
    · rw [hp]
      exact build_of rfl
    · split at hp
      · rw [show (Cursor.mk (t := t) (cap := cap) B p).next = ⟨B,p⟩ by rw [hp]; rfl]
        exact hc
      · rw [hp]
        exact build_of rfl

theorem Built.seek {q : Cursor t cap T} (hq : q.Built) (n : ℕ) : (q.seek n).Built := by
  induction n with
  | zero => exact hq
  | succ n ih => rw [succ]; exact ih.next

end Cursor
end GI.Quartic.Large.Linear.Engine
