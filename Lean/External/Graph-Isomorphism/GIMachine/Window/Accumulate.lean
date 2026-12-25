module

public import GIMachine.Window.Double
public import GraphIso.TM.Ser

@[expose] public section

/-!
# From reversed digits to a unary value

A loop processes the most significant bit first. Each intermediate
value is at most the final one, including a zero input.
-/

namespace GI.RAM.Window

open GraphIso.TM

def accumulate := Program.branch (.top 2) (.op (.push 3 true)) .skip

def advance := Program.seq twice (.seq accumulate (.op (.pop 2)))

def evaluate := Program.loop (.nonempty 2) advance

theorem accumulate_run (s : State) (b : Bool) (xs : Bits) (n : ℕ)
    (h : s.reg 2 = b :: xs) (hn : s.reg 3 = ones n) :
    Executes accumulate s (s.set 3 (ones (n+b.toNat))) 2 := by
  cases b
  · rw [Bool.toNat_false,Nat.add_zero,State.set_eq _ hn]
    exact .choose_no (by simp [Test.eval,h]) (.skip _)
  rw [Bool.toNat_true,ones_succ]
  refine Executes.choose_yes (n := 1) (by simp [Test.eval,h]) ?_
  simpa only [Op.cost,Op.apply,hn] using Executes.op s (.push 3 true)

theorem advance_run (s : State) (b : Bool) (xs : Bits) (n : ℕ)
    (h : s.reg 2 = b :: xs) (hn : s.reg 3 = ones n) (hf : s.reg 4 = []) :
    Executes advance s ((s.set 2 xs).set 3 (ones (2*n+b.toNat))) (11*n+8) := by
  have he := (twice_run s n hn hf).seq ((accumulate_run _ b xs (2*n)
    (by simp [h]) (by simp)).seq (Executes.op _ (.pop 2)))
  simp only [Op.cost,Op.apply,State.set_set,State.set_other _ (show 2 ≠ 3 by decide),
    h,List.tail_cons,State.swap_set _ (show 3 ≠ 2 by decide)] at he
  rw [show 11*n+8 = 1+(11*n+3)+(1+2+1) by omega]
  exact he

def score (xs : Bits) (n : ℕ) := ofBits xs.reverse + 2^xs.length*n

theorem score_step (b : Bool) (xs : Bits) (n : ℕ) :
    score (b::xs) n = score xs (2*n+b.toNat) := by
  simp only [score,List.reverse_cons,ofBits_append,List.length_reverse,ofBits_cons,
    ofBits_nil,List.length_cons,pow_succ]
  ring

theorem score_ge (xs : Bits) (n : ℕ) : n ≤ score xs n :=
  (Nat.le_mul_of_pos_left n (by positivity : 0 < 2^xs.length)).trans (Nat.le_add_left _ _)

theorem evaluate_run (xs : Bits) (s : State) (n : ℕ) (h : s.reg 2 = xs)
    (hn : s.reg 3 = ones n) (hf : s.reg 4 = []) :
    RunsTo evaluate s ((s.set 2 []).set 3 (ones (score xs n)))
      (11*(score xs n+1)*xs.length+1) := by
  induction xs generalizing s n with
  | nil =>
    rw [State.set_eq _ h,show score [] n = n by simp [score],State.set_eq _ hn]
    exact (Executes.loop_stop (by simp [Test.eval,h])).within
  | cons b xs ih =>
    have he := RunsTo.loop_step (b := .nonempty 2) (by simp [Test.eval,h])
      (advance_run s b xs n h hn hf).within
      (ih _ (2*n+b.toNat) (by simp) (by simp) (by simp [hf]))
    rw [State.swap_set _ (show 3 ≠ 2 by decide),State.set_set,State.set_set] at he
    rw [score_step,List.length_cons,Nat.mul_succ]
    exact he.mono (by have := score_ge xs (2*n+b.toNat); omega)

def numeral (n : ℕ) := binary (toBits n)

def readNumber := Program.seq readDigits evaluate

theorem readNumber_run (n : ℕ) (w : Bits) (s : State) (h : s.reg 0 = numeral n ++ w)
    (hd : s.reg 2 = []) (hn : s.reg 3 = []) (hf : s.reg 4 = []) :
    RunsTo readNumber s ((s.set 0 w).set 3 (ones n)) (40*(n+1)^2) := by
  have he := (readDigits_run (toBits n) w s h hd hn).seq
    (evaluate_run _ _ 0 (State.set_here ..) (by simp [hn]) (by simp [hf]))
  have h₀ : score (toBits n).reverse 0 = n := by simp [score,ofBits_toBits]
  rw [State.set_set,State.set_eq _ (show (s.set 0 w).reg 2 = [] from hd),
    h₀,List.length_reverse] at he
  apply he.mono
  have hl := length_toBits_le n
  nlinarith

end GI.RAM.Window
