module

public import GIMachine.First.Quartic.Tables.Batch
public import GIMachine.First.Affine.Upper.Loop
public import GIMachine.First.Listed.Header

@[expose] public section

/-!
# Loading the two orbit stacks

First restore the framed subgroup answer. Then move the entire
remaining word to the pending stack. The original header and all
saved data below the two stack registers are left untouched.
-/

namespace GI.RAM.First.Quartic.Tables

open Affine.Upper

def load (b : ℕ) := Program.seq (Driver.restore (31+b) 0 1)
  (.seq (transfer 0 1) (transfer 1 (32+b)))

theorem load_run (b : ℕ) (s : State) (h₀ : s.reg 0 = []) (h₁ : s.reg 1 = [])
    (hh : high b s) (xs ys : Bits) :
    RunsTo (load b) (s.set 0 (Driver.frame ys ++ xs)) (queued b s xs ys)
      (16 * ys.length + 10 * xs.length + 11) := by
  let u := s.set (31+b) ys
  have hu {i : ℕ} (h : i ≠ 31+b) : u.reg i = s.reg i := State.set_other _ h _
  have pre := Driver.restore_exec (s.set 0 (Driver.frame ys ++ xs))
    (show 31+b ≠ 0 by omega) (show 31+b ≠ 1 by omega) (by decide) ys xs
    (by rw [State.set_other _ (by omega),hh _ (by omega)])
    (by rw [State.set_other _ (by omega),h₁]) (State.set_here ..)
  rw [State.swap_set _ (show 0 ≠ 31+b by omega),State.set_set] at pre
  have h₃ : u.reg (33+b) = [] := (hu (by omega)).trans (hh _ (by omega))
  have post := Listed.park_run u xs b ((hu (by omega)).trans h₀) ((hu (by omega)).trans h₁)
    ((hu (by omega)).trans (hh _ (by omega))) h₃
  rw [Listed.bank,List.reverse_nil,State.set_eq _ (show (u.set (32+b) xs).reg (33+b) = [] by
    rw [State.set_other _ (by omega),h₃])] at post
  exact (pre.within.seq post).mono (by omega)

theorem Batch.initial_le (y : Batch) : y.initial.length ≤ y.output.length := by
  rw [output,List.length_append,Driver.frame_length]
  omega

theorem Batch.pending_le (y : Batch) : y.pending.length ≤ y.output.length := by
  rw [output,List.length_append]
  exact Nat.le_add_left _ _

theorem Batch.visit_le (y : Batch) (i : Fin y.table.rows) :
    (y.visit i).length ≤ y.output.length := by
  refine le_trans ?_ y.pending_le
  obtain ⟨a,b,he⟩ := List.append_of_mem (List.mem_finRange i)
  rw [pending,he,List.flatMap_append,List.flatMap_cons,List.length_append,List.length_append,
    Driver.frame_length]
  omega

end GI.RAM.First.Quartic.Tables
