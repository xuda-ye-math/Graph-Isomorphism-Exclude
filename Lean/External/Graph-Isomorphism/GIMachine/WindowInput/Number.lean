module

public import GIMachine.WindowInput.Divide
public import GIMachine.Window.Accumulate

@[expose] public section

/-!
# The numeral encoder

The quotient loop collects all digits least significant first. One final
transfer prefixes these digits and the end symbol to the destination.
-/

namespace GI.RAM.WindowInput

open Window Stacks GraphIso.TM

def digits (xs : Bits) := xs.flatMap fun b => Codec.nat.put b.toNat

theorem digits_length (xs : Bits) : (digits xs).length ≤ 2*xs.length := by
  induction xs with
  | nil => exact le_rfl
  | cons b xs ih =>
    change (Codec.nat.put b.toNat ++ digits xs).length ≤ _
    rw [List.length_append, Codec.nat_length, List.length_cons]
    have := b.toNat_le
    omega

def collect := Program.loop (.nonempty 3) divide

theorem collect_run (n : ℕ) (s : State) (h : s.reg 3 = ones n)
    (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) :
    RunsTo collect s ((s.set 3 []).set 6 ((digits (toBits n)).reverse ++ s.reg 6))
      (16*(n+1)^2) := by
  induction n using Nat.strong_induction_on generalizing s with
  | ind n ih =>
    cases n with
    | zero =>
      rw [ones_zero] at h
      rw [s.set_eq h, toBits, show digits [] = [] from rfl, List.reverse_nil,
        List.nil_append, State.set_id]
      exact (Executes.loop_stop (by simp [Test.eval,h])).within.mono (by decide)
    | succ n =>
      have hl : (n+1)/2 ≤ n := by omega
      have he := RunsTo.loop_step (b := .nonempty 3) (by simp [Test.eval,h,ones_succ])
        (divide_run (n+1) s h h₄ h₅) (ih ((n+1)/2) (by omega) _ (by simp)
          (by simp [h₄]) (by simp [h₅]))
      simp (disch := decide) only [State.set_here,set_order,State.set_set] at he
      rw [toBits, digits, List.flatMap_cons, List.reverse_append, List.append_assoc]
      refine he.mono ?_
      have hb := Nat.pow_le_pow_left (Nat.add_le_add_right hl 1) 2
      nlinarith

def writeNumber (i : ℕ) := Program.seq collect
  (.seq (prepend i (Codec.nat.put 2)) (transfer 6 i))

theorem writeNumber_run (i : ℕ) (hi : 6 ≠ i) (n : ℕ) (s : State)
    (h : s.reg 3 = ones n) (h₄ : s.reg 4 = []) (h₅ : s.reg 5 = []) (h₆ : s.reg 6 = [])
    (hi' : 3 ≠ i) :
    RunsTo (writeNumber i) s ((s.set 3 []).set i (numeral n ++ s.reg i))
      (40*(n+1)^2) := by
  have hc := collect_run n s h h₄ h₅
  rw [h₆,List.append_nil] at hc
  have he := hc.seq (RunsTo.seq (prepend_run i (Codec.nat.put 2) _)
    (transfer_exec _ hi (digits (toBits n)).reverse (by simp [hi])).within)
  simp only [State.set_other _ hi.symm, State.set_other _ hi'.symm,
    State.set_here, List.reverse_reverse, List.length_reverse, State.swap_set _ hi.symm,
    State.set_set, State.set_eq _ (show (s.set 3 []).reg 6 = [] from h₆)] at he
  rw [numeral,binary,List.append_assoc]
  refine he.mono ?_
  rw [show nodes (prepend i (Codec.nat.put 2)) = 7 from rfl]
  have hr := (digits_length (toBits n)).trans (Nat.mul_le_mul_left 2 (length_toBits_le n))
  nlinarith

end GI.RAM.WindowInput
