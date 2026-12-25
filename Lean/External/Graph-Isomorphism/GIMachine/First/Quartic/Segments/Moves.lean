module

public import GIMachine.First.Quartic.Segments.Code

@[expose] public section

/-!
# Temporary registers of one job

The transfer preserves the old input as a suffix. When no alignment
exists the controller appends a single failure bit and proceeds to
the remaining queue. Neither instruction touches the call stack.
-/

namespace GI.Quartic.Table.Lower.Segments

open GI.RAM GI.RAM.First.Affine

theorem mark_run (s : State) (w : Bits) :
    RunsTo mark (s.set 0 w) (s.set 0 (Control.middle w)) 5 := by
  have h := (Executes.op (s.set 0 w) (.push 0 true)).seq
    ((Executes.op _ (.push 0 false)).seq (Executes.op _ (.push 0 true)))
  simp only [Op.apply,Op.cost,State.set_here,State.set_set] at h
  exact h.within

theorem move_run (i : ℕ) (hi : i ≠ 2) (s : State) (w : Bits)
    (he : s.reg i = []) (h₂ : s.reg 2 = []) :
    RunsTo (move i) (s.set i w) (s.set 0 (w ++ s.reg 0)) (10*w.length+3) := by
  have a := transfer_exec (s.set i w) hi w (State.set_here ..)
  rw [State.set_set,State.set_eq _ he,State.set_other _ hi.symm,h₂,List.append_nil] at a
  have b := transfer_exec (s.set 2 w.reverse) (show 2 ≠ 0 by decide) w.reverse rfl
  rw [State.set_set,State.set_eq _ h₂,State.set_other _ (by decide),
    List.reverse_reverse,List.length_reverse] at b
  exact (a.seq b).within.mono (by omega)

theorem missing_run (s : State) (h₁ : s.reg 1 = []) (w : Bits) :
    RunsTo missing (s.set 0 w) (s.set 0 (Control.middle (w ++ [false]))) (10*w.length+11) := by
  have a := transfer_exec (s.set 0 w) (show 0 ≠ 1 by decide) w rfl
  rw [State.set_set,State.set_other _ (by decide),h₁,List.append_nil,
    State.swap_set _ (show 0 ≠ 1 by decide)] at a
  have b := Executes.op ((s.set 1 w.reverse).set 0 []) (.push 0 false)
  rw [Op.apply,Op.cost,State.set_here,State.set_set,State.swap_set _
    (show 1 ≠ 0 by decide) _ [false]] at b
  have c := transfer_exec ((s.set 0 [false]).set 1 w.reverse)
    (show 1 ≠ 0 by decide) w.reverse rfl
  rw [State.set_set,State.set_other _ (show 0 ≠ 1 by decide),State.set_here,
    List.reverse_reverse,List.length_reverse,
    State.set_eq _ (show (s.set 0 [false]).reg 1 = [] by
      rw [State.set_other _ (by decide),h₁]),State.set_set] at c
  have h := a.within.seq (b.within.seq (c.within.seq (mark_run s (w ++ [false]))))
  exact h.mono (by omega)

end GI.Quartic.Table.Lower.Segments
