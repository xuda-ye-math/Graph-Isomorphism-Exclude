module

public import GIMachine.WindowInput.Half

@[expose] public section

/-!
# Writing a binary digit in reverse

A halving step leaves the quotient in register three, clears the two
temporary registers, and adds the reversed symbol for the low bit to six.
-/

namespace GI.RAM.WindowInput

open Window

def outputLow : Program :=
  .branch (.nonempty 5) (.seq (.op (.pop 5)) (.seq (.op (.push 6 true))
    (.op (.push 6 false)))) (.op (.push 6 false))

theorem outputLow_run (n : ℕ) (s : State) (h : s.reg 5 = ones (n%2)) :
    RunsTo outputLow s ((s.set 5 []).set 6
      ((Codec.nat.put (n%2 == 1).toNat).reverse ++ s.reg 6)) 6 := by
  rcases Nat.mod_two_eq_zero_or_one n with h₀ | h₁
  · rw [h₀, ones_zero] at h
    rw [h₀, s.set_eq h]
    exact (RunsTo.choose_no (b := .nonempty 5) (by simp [Test.eval,h])
      (Executes.op s (.push 6 false)).within).mono (by simp [Op.cost])
  · rw [h₁, ones_succ, ones_zero] at h
    rw [h₁]
    have he := (Executes.op s (.pop 5)).seq ((Executes.op _ (.push 6 true)).seq
      (Executes.op _ (.push 6 false)))
    simp only [Op.cost,Op.apply,h,List.tail_cons,State.set_here,State.set_set,
      State.set_other _ (show 6 ≠ 5 by decide)] at he
    exact RunsTo.choose_yes (b := .nonempty 5) (by simp [Test.eval,h]) he.within

def divide := Program.seq separate (.seq (transfer 4 3) outputLow)

theorem divide_run (n : ℕ) (s : State) (h : s.reg 3 = ones n)
    (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) :
    RunsTo divide s ((s.set 3 (ones (n/2))).set 6
      ((Codec.nat.put (n%2 == 1).toNat).reverse ++ s.reg 6)) (12*(n+1)) := by
  have hs := separate_run n s h
  rw [h₄,h₅,List.append_nil,List.append_nil] at hs
  have he := hs.seq ((transfer_exec _ (show 4 ≠ 3 by decide) (ones (n/2)) (by simp)).within.seq
    (outputLow_run n _ (by simp)))
  simp (disch := decide) only [State.set_other,State.set_here,set_order,State.set_set,
    ones_length,ones_reverse,List.append_nil] at he
  rw [State.set_eq _ (show (s.set 3 (ones (n/2))).reg 4 = [] from h₄),
    State.set_eq _ (show (s.set 3 (ones (n/2))).reg 5 = [] from h₅)] at he
  exact he.mono (by omega)

end GI.RAM.WindowInput
