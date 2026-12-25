module

public import GIMachine.Encoding.Unary
public import GIMachine.Bounded

@[expose] public section

/-!
# Finite control and stack instructions

A step of a finite stack machine is a fixed tree of branches and
stack updates. The code size bounds the price of any such traversal.
Every use of `Straight` below supplies a concrete execution argument.
-/

noncomputable section

namespace GI.RAM.Stacks

def nodes : Program → ℕ
  | .skip | .op _ => 1
  | .branch _ p q | .seq p q => 1 + nodes p + nodes q
  | .loop _ p => 1 + nodes p

def Straight (p : Program) (s t : State) := RunsTo p s t (nodes p)

namespace Straight

variable {p q : Program} {s t u : State} {b : Test} {i : ℕ}

theorem skip (s : State) : Straight .skip s s := (Executes.skip s).within

theorem seq (hp : Straight p s t) (hq : Straight q t u) : Straight (.seq p q) s u :=
  RunsTo.seq hp hq

theorem yes (hb : b.eval s = true) (hp : Straight p s t) :
    Straight (.branch b p q) s t :=
  (RunsTo.choose_yes hb (q := q) hp).mono (Nat.le_add_right _ _)

theorem no (hb : b.eval s = false) (hq : Straight q s t) :
    Straight (.branch b p q) s t :=
  (RunsTo.choose_no hb (p := p) hq).mono
    (Nat.add_le_add_right (Nat.le_add_right 1 (nodes p)) (nodes q))

theorem push (s : State) (i : ℕ) (d : Bool) :
    Straight (.op (.push i d)) s (s.set i (d :: s.reg i)) :=
  (Executes.op s (.push i d)).within

theorem pop (s : State) (i : ℕ) :
    Straight (.op (.pop i)) s (s.set i (s.reg i).tail) :=
  (Executes.op s (.pop i)).within

end Straight

def prepend (i : ℕ) : Bits → Program
  | [] => .skip
  | b :: w => .seq (prepend i w) (.op (.push i b))

theorem prepend_run (i : ℕ) (w : Bits) (s : State) :
    Straight (prepend i w) s (s.set i (w ++ s.reg i)) := by
  induction w with
  | nil => rw [List.nil_append,State.set_id]; exact .skip s
  | cons b w ih =>
    have h := ih.seq (Straight.push _ i b)
    rwa [State.set_here,State.set_set] at h

def branch (i : ℕ) : ℕ → (ℕ → Program) → Program
  | 0, _ => .skip
  | n+1, f => .branch (.top i)
      (.seq (.op (.pop i)) (branch i n (fun j => f (j+1))))
      (.seq (.op (.pop i)) (f 0))

theorem branch_run {i n j : ℕ} {f : ℕ → Program} {w : Bits} {s t : State}
    (hj : j < n) (hs : s.reg i = ones j ++ false :: w)
    (h : Straight (f j) (s.set i w) t) :
    Straight (branch i n f) s t := by
  induction n generalizing s j f with
  | zero => omega
  | succ n ih =>
    rw [branch]
    cases j with
    | zero =>
      refine .no (by simp [Test.eval,hs]) ((Straight.pop s i).seq ?_)
      rw [hs]
      exact h
    | succ j =>
      rw [ones_succ,List.cons_append] at hs
      refine .yes (by simp [Test.eval,hs]) ((Straight.pop s i).seq ?_)
      apply ih (Nat.lt_of_succ_lt_succ hj)
      · rw [State.set_here,hs,List.tail_cons]
      · rw [State.set_set]
        exact h

end GI.RAM.Stacks
