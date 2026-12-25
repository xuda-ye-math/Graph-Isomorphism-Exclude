module

public import GIMachine.Execution

@[expose] public section

/-!
# Budgeted block semantics

Bounds in this file exclude external I/O and can be used inside an
arbitrary context. They always carry an exact finite execution.
-/

namespace GI.RAM

def RunsTo (p : Program) (s t : State) (limit : Nat) : Prop :=
  ∃ n, Executes p s t n ∧ n ≤ limit

variable {p q : Program} {s t u : State} {n m : Nat} {b : Test}

theorem Executes.within (h : Executes p s t n) : RunsTo p s t n := ⟨n, h, Nat.le_refl _⟩

theorem RunsTo.mono (h : RunsTo p s t n) (hle : n ≤ m) : RunsTo p s t m := by
  obtain ⟨k, e, h⟩ := h
  exact ⟨_, e, Nat.le_trans h hle⟩

theorem RunsTo.seq (a : RunsTo p s t n) (b : RunsTo q t u m) :
    RunsTo (.seq p q) s u (1+n+m) := by
  obtain ⟨_, e, h⟩ := a
  obtain ⟨_, f, k⟩ := b
  exact ⟨_, e.seq f, by omega⟩

theorem RunsTo.loop_step (hb : b.eval s = true) (a : RunsTo p s t n)
    (c : RunsTo (.loop b p) t u m) : RunsTo (.loop b p) s u (1+n+m) := by
  obtain ⟨_, e, h⟩ := a
  obtain ⟨_, f, k⟩ := c
  exact ⟨_, Executes.loop_step hb e f, by omega⟩

theorem RunsTo.choose_yes (hb : b.eval s = true) (a : RunsTo p s t n) :
    RunsTo (.branch b p q) s t (1+n) := by
  obtain ⟨_, e, h⟩ := a
  exact ⟨_, Executes.branch (by simpa only [hb, ↓reduceIte]), by omega⟩

theorem RunsTo.choose_no (hb : b.eval s = false) (a : RunsTo q s t n) :
    RunsTo (.branch b p q) s t (1+n) := by
  obtain ⟨_, e, h⟩ := a
  exact ⟨_, Executes.branch (by simpa only [hb, Bool.false_eq_true, ↓reduceIte]), by omega⟩

theorem RunsTo.application {x y : Bits} (h : RunsTo p (State.initial x) s n)
    (out : s.reg 1 = y) (bound : x.length + n + y.length ≤ m) : RunsIn p x y m := by
  obtain ⟨_, e, h⟩ := h
  exact ⟨_, _, e.halts, out, by omega⟩

end GI.RAM
