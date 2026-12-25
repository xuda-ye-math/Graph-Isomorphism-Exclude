module

public import GIMachine.Window.Generators

@[expose] public section

/-!
# Finalizing a generator list on the output stack
-/

namespace GI.RAM.Window

variable {n : ℕ}

def finishGens := Program.seq (transfer 7 1) (prependUnary 8 1)

theorem finishGens_run (ps : List (Table n)) (s : State) (h₇ : s.reg 7 = [])
    (h₈ : s.reg 8 = []) :
    RunsTo finishGens ((s.set 7 (records ps).reverse).set 8 (ones ps.length))
      (s.set 1 (((Codec.permutation n).list.put ps) ++ s.reg 1))
      (10*(n+1)^2 * ps.length + 5) := by
  let t := (s.set 7 (records ps).reverse).set 8 (ones ps.length)
  have he := (transfer_exec t (show 7 ≠ 1 by decide) (records ps).reverse (by simp [t])).seq
    (prependUnary_exec _ (show 8 ≠ 1 by decide) ps.length (by simp [t]))
  simp (disch := decide) only [t,List.reverse_reverse,List.length_reverse,set_order,
    State.set_set,State.set_here,State.set_other] at he
  rw [State.set_eq _ h₇,State.swap_set _ (show 1 ≠ 8 by decide),State.set_set,
    State.set_set,State.set_eq _ h₈] at he
  change RunsTo _ _ (s.set 1 ((Codec.nat.put ps.length ++ records ps) ++ s.reg 1)) _
  rw [List.append_assoc]
  refine he.within.mono ?_
  have hl := records_bound ps
  ring_nf at hl ⊢
  omega

def readGens := Program.seq scanGens finishGens

theorem readGens_run (ps : List (Table n)) (w : Bits) (s : State)
    (h : s.reg 0 = tagged 10 both ps ++ w) (hd : ready s) :
    RunsTo readGens s ((s.set 0 w).set 1 (((Codec.permutation n).list.put ps) ++ s.reg 1))
      (300*(n+1)^3 * ps.length + 32) := by
  have he := (scanGens_run ps w s h hd).seq (finishGens_run ps _ hd.2.1 hd.2.2)
  rw [State.set_other _ (show 1 ≠ 0 by decide)] at he
  refine he.mono ?_
  ring_nf
  omega

end GI.RAM.Window
