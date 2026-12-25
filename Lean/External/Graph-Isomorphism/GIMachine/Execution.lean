module

public import GIModel.Program

@[expose] public section

/-!
# Exact execution and composition

The natural-number fuel is a verification device. The object program does
not receive a clock or a claimed bound as input.
-/

namespace GI.RAM

variable {p q : Program} {s t u : State} {n m : Nat} {cfg : Config}

theorem Halts.run_eq (h : Halts cfg n t) (fuel : Nat) (hle : n ≤ fuel) :
    run fuel cfg = some (n, t) := by
  induction h generalizing fuel with
  | done => cases fuel <;> rfl
  | @next p k s t c n cfg move tail ih =>
    have pos := step_positive p k s
    rw [move] at pos
    change 0 < c at pos
    cases fuel with
    | zero => omega
    | succ f => simp [run, move, ih f (by omega)]

theorem halts_of_run (fuel : Nat) (h : run fuel cfg = some (n, t)) :
    Halts cfg n t := by
  induction fuel generalizing cfg n with
  | zero =>
    rcases cfg with ⟨_ | ⟨p, k⟩, s⟩
    · simp [run] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .done _
    · simp [run] at h
  | succ f ih =>
    rcases cfg with ⟨_ | ⟨p, k⟩, s⟩
    · simp [run] at h
      obtain ⟨rfl, rfl⟩ := h
      exact .done _
    · obtain ⟨c, next, move⟩ : ∃ c next, step p k s = (c, next) := ⟨_, _, rfl⟩
      simp [run, move, Option.map_eq_some_iff] at h
      obtain ⟨m, hrun, rfl⟩ := h
      exact .next move (ih hrun)

theorem Halts.unique (h : Halts cfg n t) (h' : Halts cfg m u) : n = m ∧ t = u := by
  have e := h.run_eq (n + m) (by omega)
  rw [h'.run_eq _ (by omega)] at e
  simpa [eq_comm] using e

theorem RunsIn.mono {x y : Bits} (h : RunsIn p x y n) (hm : n ≤ m) :
    RunsIn p x y m := by
  obtain ⟨c, s, run, output, cost⟩ := h
  exact ⟨c, s, run, output, Nat.le_trans cost hm⟩

theorem RunsIn.unique {x y z : Bits} (h : RunsIn p x y n) (h' : RunsIn p x z m) :
    y = z := by
  obtain ⟨_, _, h, rfl, _⟩ := h
  obtain ⟨_, _, h', rfl, _⟩ := h'
  rw [(h.unique h').2]

/-- A complete execution of a block is stable under any continuation. -/
def Executes (p : Program) (s t : State) (n : Nat) : Prop :=
  ∀ ⦃k : List Program⦄ ⦃v : State⦄ ⦃m : Nat⦄, Halts ⟨k, t⟩ m v →
    Halts ⟨p :: k, s⟩ (n + m) v

theorem Executes.halts (h : Executes p s t n) : Halts ⟨[p], s⟩ n t := by
  simpa using h (.done t)

theorem Executes.skip (s : State) : Executes .skip s s 1 := by
  intro k v m h
  exact .next rfl h

theorem Executes.op (s : State) (a : Op) :
    Executes (.op a) s (a.apply s) (a.cost s) := by
  intro k v m h
  exact .next rfl h

theorem Executes.seq (h : Executes p s t n) (g : Executes q t u m) :
    Executes (.seq p q) s u (1 + n + m) := by
  intro k v l f
  simp only [Nat.add_assoc]
  exact .next rfl (h (g f))

theorem Executes.branch {b : Test}
    (h : Executes (if b.eval s then p else q) s t n) :
    Executes (.branch b p q) s t (1 + n) := by
  intro k v l f
  rw [Nat.add_assoc]
  exact .next rfl (h f)

theorem Executes.loop_stop {b : Test} (hb : b.eval s = false) :
    Executes (.loop b p) s s 1 := by
  intro k v l f
  exact .next (by simp [step, hb]) f

theorem Executes.loop_step {b : Test} (hb : b.eval s = true)
    (body : Executes p s t n) (rest : Executes (.loop b p) t u m) :
    Executes (.loop b p) s u (1 + n + m) := by
  intro k v l f
  simp only [Nat.add_assoc]
  exact .next (by simp [step, hb]) (body (rest f))

end GI.RAM
