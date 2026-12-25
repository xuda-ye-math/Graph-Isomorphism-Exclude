module

public import GIMachine.Graph.Recovery.Paid
public import GIMachine.Graph.Recovery.Reset
public import GIMachine.WindowInput.Rename

@[expose] public section

/-!
# Invoking a witness solver in a formula layout

Swap the input register with the first unused register, protect the
live ports and the output suffix, and leave the reply one slot above.
The swap is a static renaming of the program.
-/

namespace GI.RAM.Recovery
open Formula First.Restrict.Shift

variable {k : ℕ} {s : State}

theorem input_state (hk : 0 < k) (free : ∀ j, k ≤ j → s.reg j = [])
    (mem : s.mem = fun _ => false) (w : Bits) :
    embed k (s.rename (Equiv.swap 0 k)) (State.initial w) =
      (s.set k w).rename (Equiv.swap 0 k) := by
  simp only [embed,State.rename,State.initial,State.set,mem,State.mk.injEq,and_true]
  funext j
  simp only [Function.comp_apply,Equiv.symm_swap,Equiv.swap_apply_def]
  split_ifs <;> first | rfl | omega | exact (free j (by omega)).symm

theorem output_state (free : ∀ j, k ≤ j → s.reg j = [])
    (mem : s.mem = fun _ => false) (v : Bits) :
    embed k (s.rename (Equiv.swap 0 k)) (cleanOutput v) =
      (s.set (k+1) v).rename (Equiv.swap 0 k) := by
  simp only [embed,State.rename,cleanOutput,State.initial,State.set,mem,State.mk.injEq,and_true]
  funext j
  simp only [Function.comp_apply,Equiv.symm_swap,Equiv.swap_apply_def]
  split_ifs <;> first | rfl | contradiction | omega | exact (free k le_rfl).symm | exact (free j (by omega)).symm

def invoke (k : ℕ) (p : Program) := (code k p).rename (Equiv.swap 0 k).symm

theorem invoke_run {p : Program} {w v : Bits} {t : ℕ}
    (h : RunsTo p (State.initial w) (cleanOutput v) t) (hk : 0 < k)
    (free : ∀ j, k ≤ j → s.reg j = []) (mem : s.mem = fun _ => false) :
    RunsTo (invoke k p) (s.set k w) (s.set (k+1) v) t := by
  have step := First.Restrict.Shift.run k (s.rename (Equiv.swap 0 k)) h
  rw [input_state hk free mem,output_state free mem] at step
  have done := step.rename (Equiv.swap 0 k).symm
  rw [State.rename_symm,State.rename_symm] at done
  exact done

end GI.RAM.Recovery
