module

public import GIMachine.Bounded

@[expose] public section

/-!
# Length growth of a register during a finite execution

Every instruction adds at most one bit to any given register and
costs at least one step. Saved continuation words therefore have a
bound even when a local routine reuses a previous saved word.
-/

namespace GI.RAM.Driver

private theorem op_length (a : Op) (s : State) (i : ℕ) :
    ((a.apply s).reg i).length ≤ (s.reg i).length + 1 := by
  cases a <;> simp only [Op.apply, State.set] <;>
    first | (split <;> simp_all) | omega
  omega

private theorem step_length (p : Program) (k : List Program) (s : State) (i : ℕ) :
    ((step p k s).2.state.reg i).length ≤ (s.reg i).length + (step p k s).1 := by
  cases p with
  | op a => exact Nat.le_trans (op_length a s i) (Nat.add_le_add_left (a.positive s) _)
  | _ => simp [step]

private theorem halt_length {z : Config} {n : ℕ} {t : State} (h : Halts z n t) (i : ℕ) :
    (t.reg i).length ≤ (z.state.reg i).length + n := by
  induction h with
  | done => exact Nat.le_refl _
  | @next p k s t c n cfg move _ ih =>
    have he := step_length p k s i
    rw [move] at he
    rw [← Nat.add_assoc]
    exact Nat.le_trans ih (Nat.add_le_add_right he n)

theorem register_length {p : Program} {s t : State} {n : ℕ} (h : RunsTo p s t n) (i : ℕ) :
    (t.reg i).length ≤ (s.reg i).length + n := by
  obtain ⟨m, exec, bound⟩ := h
  exact Nat.le_trans (halt_length exec.halts i) (Nat.add_le_add_left bound _)

end GI.RAM.Driver
