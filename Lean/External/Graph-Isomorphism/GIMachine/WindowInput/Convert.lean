module

public import GIMachine.WindowInput.Wire

@[expose] public section

/-!
# A fixed input program for the window solver

The first estimate is the direct cost of packet conversion. The second
is the common envelope used when composing it with the solver and decoder.
Both cover arbitrary degrees and generator lists.
-/

namespace GI.RAM.WindowInput

open Window GI.Faithful.Window

theorem convert_cost (q : Task) (w : Bits) (s : State)
    (h : s.reg 0 = q.encode ++ w) (hd : ready s) :
    RunsTo convert s ((s.set 0 w).set 1 (start q ++ s.reg 1))
      (1520*(q.n+1)^4*(q.gens.length+1)) := by
  rw [local_eq] at h
  rw [start_eq]
  exact assemble q.gens q.shift (List.ofFn q.mark) List.length_ofFn w s h hd

theorem convert_run (q : Task) (w : Bits) (s : State)
    (h : s.reg 0 = q.encode ++ w) (hd : ready s) :
    RunsTo convert s ((s.set 0 w).set 1 (start q ++ s.reg 1))
      (100000*(q.n+1)^5*(q.gens.length+1)) :=
  (convert_cost q w s h hd).mono (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by decide)
    (Nat.pow_le_pow_right (by omega) (by decide))))

end GI.RAM.WindowInput
