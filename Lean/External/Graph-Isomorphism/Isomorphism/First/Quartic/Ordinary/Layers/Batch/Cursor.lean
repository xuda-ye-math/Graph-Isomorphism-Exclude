module

public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# A cursor for a sequence of independent scripts

A cursor stores the next index and the unconsumed suffix of the
reply tape. When a component exposes an unanswered request the cursor
stays put. This makes it possible to scan to any prefix using only
the original tape length and the number of components as bounds.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.RAM GI.RAM.Formula GI.RAM.Quartic.Aligned.Common GI.RAM.First.Image

namespace Batch

def remaining {n : ℕ} (l : Fin n → Script) (j : ℕ) :=
  ((List.finRange n).drop j).flatMap l

structure Cursor {n : ℕ} (l : Fin n → Script) (b : Bool) (v : Bits) where
  pos : ℕ
  within : pos ≤ n
  rest : Bits
  served : Served (remaining l pos) rest b v

variable {n : ℕ} {l : Fin n → Script} {b : Bool} {v w : Bits}

theorem remaining_step {j : ℕ} (hj : j < n) :
    remaining l j = l ⟨j,hj⟩ ++ remaining l (j+1) := by
  have h : j < (List.finRange n).length := by simpa using hj
  unfold remaining
  rw [List.drop_eq_getElem_cons h,List.flatMap_cons,List.getElem_finRange]
  rfl

theorem left_over {L : Script} (h : Served L w true v) : v.length ≤ w.length := by
  induction L generalizing w with
  | nil => cases h; exact le_rfl
  | cons p L ih =>
    cases h with
    | read _ _ t =>
      rw [List.length_append]
      exact (ih t).trans (Nat.le_add_left _ _)

namespace Cursor

def start (h : Served ((List.finRange n).flatMap l) w b v) : Cursor l b v :=
  ⟨0,Nat.zero_le _,w,by simpa only [remaining,List.drop_zero] using h⟩

variable (x : Cursor l b v)

private theorem nil (a : Served [] w b v) : b = true ∧ w = v := by
  cases a
  exact ⟨rfl,rfl⟩

theorem exhausted (h : x.pos = n) : b = true ∧ x.rest = v := by
  have a := x.served
  rw [remaining,h,List.drop_eq_nil_of_le (by simp),List.flatMap_nil] at a
  exact nil a

structure Port (h : x.pos < n) where
  complete : Bool
  tail : Bits
  visit : Served (l ⟨x.pos,h⟩) x.rest complete tail
  after : complete = true → Served (remaining l (x.pos+1)) tail b v
  pause : complete = false → b = false ∧ tail = v

def port (h : x.pos < n) : x.Port h := Classical.choice (by
  have g := x.served
  rw [remaining_step h] at g
  obtain ⟨c,y,a,z,t⟩ := g.split
  exact ⟨⟨c,y,a,z,t⟩⟩)

def next : Cursor l b v :=
  if h : x.pos < n then
    if e : (x.port h).complete = true then
      ⟨x.pos+1,h,(x.port h).tail,(x.port h).after e⟩
    else x
  else x

theorem advanced (h : x.pos < n) (e : (x.port h).complete = true) :
    x.next.pos = x.pos+1 ∧ x.next.rest = (x.port h).tail := by
  rw [next,dite_eq_left h,dite_eq_left e]
  exact ⟨rfl,rfl⟩

theorem paused (h : x.pos < n) (e : (x.port h).complete = false) :
    x.next = x := by
  rw [next,dite_eq_left h,dite_eq_right (by simp [e])]

theorem stopped (h : ¬x.pos < n) : x.next = x := by
  rw [next,dite_eq_right h]

theorem smaller : x.next.rest.length ≤ x.rest.length := by
  by_cases h : x.pos < n
  · cases e : (x.port h).complete with
    | false => rw [x.paused h e]
    | true =>
      have g := (x.port h).visit
      rw [e] at g
      rw [(x.advanced h e).2]
      exact left_over g
  rw [x.stopped h]

end Cursor

end Batch

end GI.Quartic.OrdinaryRAM.Regular.Layers

