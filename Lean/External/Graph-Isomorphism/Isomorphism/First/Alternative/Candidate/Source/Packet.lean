module

public import GIMachine.Encoding.Unary

@[expose] public section

/-!
# Retaining the parent degree without modifying the request

After reading the degree into a counter the finite program restores
its terminator and distributes the unary counter to both destinations.
No bit in the remainder has to be inspected.
-/

namespace GI.Graph.FirstPlans.Alternative.Candidate.Source

open GI.RAM

def retain (slot scratch parent : ℕ) : Program :=
  .seq (readUnary slot scratch)
    (.seq (.op (.push slot false)) (distribute scratch slot parent))

theorem retain_run {slot scratch parent : ℕ} (s : State) (n : ℕ) (rest : Bits)
    (hi : slot ≠ scratch) (hj : slot ≠ parent) (hk : scratch ≠ parent)
    (word : s.reg slot = Codec.nat.put n ++ rest)
    (empty : s.reg scratch = []) (vacant : s.reg parent = []) :
    Executes (retain slot scratch parent) s (s.set parent (ones n)) (12*n+7) := by
  have first := readUnary_exec s hi n rest word
  rw [empty,List.append_nil] at first
  let t := (s.set slot rest).set scratch (ones n)
  have push : Executes (.op (.push slot false)) t (t.set slot (false::rest)) 1 := by
    simpa [Op.apply,Op.cost,t,hi] using Executes.op t (.push slot false)
  have both := distribute_exec (t.set slot (false::rest)) hi.symm hk hj (ones n)
    (by simp [t,hi.symm])
  have run := first.seq (push.seq both)
  simp only [t,ones_reverse,ones_length,State.set_here,State.set_other _ hi,State.set_other _ hj.symm,
    State.set_other _ hk.symm,vacant,List.append_nil,State.swap_set _ hi.symm,
    State.set_set,State.set_eq _ empty,← wire_unary,State.set_eq _ word] at run
  rw [show 12*n+7 = 1+(4*n+3)+(1+1+(8*n+1)) by omega]
  exact run

end GI.Graph.FirstPlans.Alternative.Candidate.Source
