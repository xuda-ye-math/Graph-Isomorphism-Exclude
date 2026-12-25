module

public import GIMachine.Window.Table

@[expose] public section

/-!
# Recovering the right-coset shift

The closed procedure provides both directions. Its inverse row
already has the convention needed by the right-coset interface.
-/

namespace GI.RAM.Window

variable {n : ℕ} (p : Table n)

def reverseTable := Program.seq skipTable pushTable

theorem reverseTable_run (s : State) (w : Bits) (h : s.reg 0 = both p ++ w) (hd : clean s) :
    RunsTo reverseTable s
      ((s.set 0 w).set 7 (((Codec.permutation n).put p⁻¹).reverse ++ s.reg 7))
      (252*(n+1)^3) := by
  rw [both,List.append_assoc] at h
  have he := (skipTable_run p s _ h hd).seq
    (pushTable_run p⁻¹ _ w (State.set_here ..) hd)
  rw [State.set_other _ (show 7 ≠ 0 by decide),State.set_set] at he
  exact he.mono (by have : 0 < (n+1)^3 := by positivity
                    omega)

def representative := Program.seq reverseTable (transfer 7 1)

theorem representative_run (s : State) (w : Bits) (h : s.reg 0 = both p ++ w) (hd : clean s)
    (he : s.reg 7 = []) :
    RunsTo representative s ((s.set 0 w).set 1 ((Codec.permutation n).put p⁻¹ ++ s.reg 1))
      (260*(n+1)^3) := by
  have hr := (reverseTable_run p _ _ h hd).seq
    (transfer_exec _ (show 7 ≠ 1 by decide) _ (State.set_here ..)).within
  simp (disch := decide) only [he,List.append_nil,List.reverse_reverse,List.length_reverse,
    State.set_set,State.set_other] at hr
  rw [State.set_eq _ (show (s.set 0 w).reg 7 = [] from he)] at hr
  have hl := table_length p⁻¹
  refine hr.mono ?_
  ring_nf at hl ⊢
  omega

def skipNumber := Program.seq readNumber (clear 3)

theorem skipNumber_run (n : ℕ) (s : State) (w : Bits) (h : s.reg 0 = numeral n ++ w)
    (hd : clearDigits s) : RunsTo skipNumber s (s.set 0 w) (44*(n+1)^2) := by
  have he := (readNumber_run n _ s h hd.1 hd.2.1 hd.2.2).seq
    (clear_exec _ 3 _ (State.set_here ..)).within
  rw [State.set_set,State.set_eq _ (show (s.set 0 w).reg 3 = [] from hd.2.1),ones_length] at he
  refine he.mono ?_
  ring_nf
  omega

def heading := Program.seq representative skipNumber

theorem heading_run (s : State) (w : Bits) (h : s.reg 0 = both p ++ (numeral n ++ w))
    (hd : clean s) (he : s.reg 7 = []) :
    RunsTo heading s ((s.set 0 w).set 1 ((Codec.permutation n).put p⁻¹ ++ s.reg 1))
      (306*(n+1)^3) := by
  have hr := (representative_run p s _ h hd he).seq
    (skipNumber_run n _ w (by simp) hd.1.1)
  rw [set_order _ (show 0 < 1 by decide),State.set_set] at hr
  refine hr.mono ?_
  ring_nf
  omega

end GI.RAM.Window
