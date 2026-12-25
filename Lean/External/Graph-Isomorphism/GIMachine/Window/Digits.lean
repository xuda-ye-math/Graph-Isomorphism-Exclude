module

public import GIMachine.Stacks.Branch

@[expose] public section

/-!
# The three-letter code for binary numerals

A zero bit, a one bit, and the end marker have unary labels zero,
one, and two. Read one numeral and leave the following record intact.
-/

namespace GI.RAM.Window

open Stacks

def binary (xs : Bits) : Bits := xs.flatMap (fun b => Codec.nat.put b.toNat) ++ Codec.nat.put 2

theorem binary_nil : binary [] = Codec.nat.put 2 := rfl

theorem binary_cons (b : Bool) (xs : Bits) :
    binary (b::xs) = Codec.nat.put b.toNat ++ binary xs := by
  simp [binary]

def emit : Nat → Program
  | 0 => .op (.push 2 false)
  | 1 => .op (.push 2 true)
  | _ => .op (.pop 3)

def digit : Program := branch 0 3 emit

theorem digit_small : nodes digit ≤ 20 := by decide

theorem digit_run (s : State) (b : Bool) (w : Bits)
    (h : s.reg 0 = Codec.nat.put b.toNat ++ w) :
    RunsTo digit s ((s.set 0 w).set 2 (b :: s.reg 2)) 20 := by
  have hr : Straight digit s ((s.set 0 w).set 2 (b :: s.reg 2)) := by
    apply branch_run (show b.toNat < 3 from Nat.lt_of_le_of_lt (Bool.toNat_le _) (by decide))
      (h.trans (wire_unary _ _))
    cases b <;> exact Straight.push _ _ _
  exact RunsTo.mono hr digit_small

theorem digit_end (s : State) (w : Bits) (h : s.reg 0 = Codec.nat.put 2 ++ w)
    (hf : s.reg 3 = [true]) : RunsTo digit s ((s.set 0 w).set 3 []) 20 := by
  have hr : Straight digit s ((s.set 0 w).set 3 []) := by
    apply branch_run (show 2 < 3 by decide) (h.trans (wire_unary _ _))
    have he := Straight.pop (s.set 0 w) 3
    rw [State.set_other _ (show 3 ≠ 0 by decide),hf,List.tail_cons] at he
    exact he
  exact RunsTo.mono hr digit_small

theorem set_order (s : State) {i j : ℕ} (h : j < i) (u v : Bits) :
    (s.set i u).set j v = (s.set j v).set i u := s.swap_set h.ne' _ _

def scan := Program.loop (.nonempty 3) digit

theorem scan_run (xs w : Bits) (s : State) (h : s.reg 0 = binary xs ++ w)
    (hf : s.reg 3 = [true]) :
    RunsTo scan s (((s.set 0 w).set 2 (xs.reverse ++ s.reg 2)).set 3 [])
      (22*(xs.length+1)) := by
  have hb : Test.eval s (.nonempty 3) = true := by simp [Test.eval,hf]
  induction xs generalizing s with
  | nil =>
    rw [binary_nil] at h
    have he := RunsTo.loop_step (b := .nonempty 3) hb (digit_end _ _ h hf)
      ((Executes.loop_stop (by simp [Test.eval])).within)
    simp only [List.reverse_nil,List.nil_append,List.length_nil]
    have hs : (s.set 0 w).reg 2 = s.reg 2 := rfl
    rw [State.set_eq _ hs]
    exact he
  | cons b xs ih =>
    rw [binary_cons,List.append_assoc] at h
    have he := RunsTo.loop_step hb (digit_run s b _ h)
      (ih _ (by simp) (by simp [hf]) (by simp [Test.eval,hf]))
    simp (disch := decide) only [set_order,State.set_set,State.set_here] at he
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons]
    exact he.mono (by omega)

def readDigits := Program.seq (.op (.push 3 true)) scan

theorem readDigits_run (xs w : Bits) (s : State) (h : s.reg 0 = binary xs ++ w)
    (hd : s.reg 2 = []) (hf : s.reg 3 = []) :
    RunsTo readDigits s ((s.set 0 w).set 2 xs.reverse) (22*(xs.length+1)+2) := by
  have he := (Executes.op s (.push 3 true)).within.seq
    (scan_run xs w _ (by simp [Op.apply,h]) (by simp [Op.apply,hf]))
  simp (disch := decide) only [Op.cost,Op.apply,set_order,State.set_set,
    State.set_other,hd,List.append_nil] at he
  rw [State.set_eq _ (show ((s.set 0 w).set 2 xs.reverse).reg 3 = [] from hf)] at he
  exact he.mono (by omega)

end GI.RAM.Window
