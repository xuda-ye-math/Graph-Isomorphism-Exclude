module

public import GIMachine.Driver.Stack
public import GIMachine.Link

@[expose] public section

/-!
# Executions uniform over caller-owned storage

A batch is a proof about a single finite bit program. Its starting and
ending states may depend on the untouched caller, and its time bound is
uniform. Only the proof sees the index.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM GI.RAM.Driver

abbrev Stores (E : Type*) := E → State

variable {E : Type*} {p q r : Program} {s t u : Stores E} {n m : ℕ}

def Batch (p : Program) (s t : Stores E) (n : ℕ) : Prop :=
  ∀ a, RunsTo p (s a) (t a) n

theorem Batch.seq (h : Batch p s t n) (g : Batch q t u m) :
    Batch (.seq p q) s u (1+n+m) := fun a => (h a).seq (g a)

theorem Batch.mono (h : Batch p s t n) (le : n ≤ m) :
    Batch p s t m := fun a => (h a).mono le

def Leads (p : Program) (s : Stores E) (q : Program) (t : Stores E) (n : ℕ) : Prop :=
  ∀ ⦃u m⦄, Batch q t u m → Batch p s u (n+m)

theorem Batch.leads (h : Batch p s t n) (q : Program) :
    Leads (.seq p q) s q t (1+n) := fun _ _ g => h.seq g

theorem Leads.yes {b : Test} (h : ∀ a, b.eval (s a) = true) :
    Leads (.branch b p q) s p s 1 := fun _ _ g a => RunsTo.choose_yes (h a) (g a)

theorem Leads.no {b : Test} (h : ∀ a, b.eval (s a) = false) :
    Leads (.branch b p q) s q s 1 := fun _ _ g a => RunsTo.choose_no (h a) (g a)

theorem Leads.trans (h : Leads p s q t n) (g : Leads q t r u m) :
    Leads p s r u (n+m) := by
  intro v l f
  rw [Nat.add_assoc]
  exact h (g f)

structure Channel (X E : Type*) where
  saved : ℕ
  stop : ℕ
  apart : saved ≠ stop
  request : X → Stores E
  reply : X → Stores E
  request_clean : ∀ x a, (request x a).reg stop = []
  reply_clean : ∀ x a, (reply x a).reg stop = []

namespace Channel

variable {X : Type*} (C : Channel X E) (x : X) (w : Bits)

def Good (s : Stores E) : Prop := ∀ a, (s a).reg C.stop = []

def before : Stores E := fun a => (C.request x a).set C.saved w

def after : Stores E := fun a => (C.reply x a).set C.saved w

def pause : Stores E := fun a => (C.before x w a).set C.stop [true]

theorem before_good : C.Good (C.before x w) := by
  intro a
  simp [before,C.apart.symm,C.request_clean]

theorem after_good : C.Good (C.after x w) := by
  intro a
  simp [after,C.apart.symm,C.reply_clean]

theorem yield_run : Batch (.op (.push C.stop true)) (C.before x w) (C.pause x w) 1 := by
  intro a
  have h := Executes.op (C.before x w a) (.push C.stop true)
  simp only [Op.apply,Op.cost,C.before_good x w a] at h
  exact h.within

theorem tag_run (f : Bool) :
    Batch (.op (.push C.saved f)) (C.pause x w) (C.pause x (f::w)) 1 := by
  intro a
  have h := Executes.op (C.pause x w a) (.push C.saved f)
  simp only [pause,before,Op.apply,Op.cost,State.set_other _ C.apart,State.set_here,
    State.swap_set _ C.apart.symm,State.set_set] at h
  exact h.within

theorem pop_run (f : Bool) :
    Batch (.op (.pop C.saved)) (C.after x (f::w)) (C.after x w) 1 := by
  intro a
  have h := Executes.op (C.after x (f::w) a) (.pop C.saved)
  simp only [after,Op.apply,Op.cost,State.set_here,List.tail_cons,State.set_set] at h
  exact h.within

end Channel

end GI.Graph.FirstPlans.Alternative.Candidate.Source
