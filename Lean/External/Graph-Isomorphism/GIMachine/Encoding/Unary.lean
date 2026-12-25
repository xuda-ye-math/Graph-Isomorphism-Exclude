module

public import GIMachine.Copy
public import GIModel.Codec

@[expose] public section

/-!
# Reading and writing a unary field in the bit machine

A counter register holds a run of one bits. On the wire the zero terminator
is mandatory. The execution theorems keep the untouched tail explicit.
-/

namespace GI.RAM

def ones (n : Nat) : Bits := List.replicate n true

@[simp] theorem ones_zero : ones 0 = [] := rfl

theorem ones_succ (n : Nat) : ones (n+1) = true :: ones n := List.replicate_succ ..

@[simp] theorem ones_length (n : Nat) : (ones n).length = n := List.length_replicate

@[simp] theorem ones_reverse (n : Nat) : (ones n).reverse = ones n := List.reverse_replicate ..

theorem ones_add (n m : Nat) : ones (n + m) = ones n ++ ones m :=
  List.replicate_add ..

theorem ones_append_true (n : Nat) (w : Bits) :
    ones n ++ true :: w = ones (n + 1) ++ w := by
  rw [ones_add, List.append_assoc]
  rfl

theorem wire_unary (n : Nat) (rest : Bits) :
    Codec.nat.put n ++ rest = ones n ++ false :: rest := by
  change (ones n ++ [false]) ++ rest = _
  rw [List.append_assoc]
  rfl

def readOnes (i j : Nat) : Program :=
  .loop (.top i) (.seq (.op (.push j true)) (.op (.pop i)))

def readUnary (i j : Nat) : Program := .seq (readOnes i j) (.op (.pop i))

variable {i j : Nat}

theorem readOnes_exec (s : State) (hij : i ≠ j) (n : Nat) (rest : Bits)
    (hi : s.reg i = ones n ++ false :: rest) :
    Executes (readOnes i j) s ((s.set i (false :: rest)).set j (ones n ++ s.reg j))
      (4 * n + 1) := by
  induction n generalizing s with
  | zero =>
    simp only [ones_zero, List.nil_append] at hi ⊢
    rw [s.set_eq hi, State.set_id]
    exact .loop_stop (by simp [Test.eval, hi])
  | succ n ih =>
    rw [ones_succ, List.cons_append] at hi
    let t := s.set j (true :: s.reg j)
    have hp : Executes (.op (.pop i)) t (t.set i (ones n ++ false :: rest)) 1 := by
      simpa [Op.apply, Op.cost, t, hij, hi] using Executes.op t (.pop i)
    have e := Executes.loop_step (b := .top i) (by simp [Test.eval, hi])
      ((Executes.op s (.push j true)).seq hp) (ih _ (State.set_here ..))
    simp only [Op.cost, t, State.set_set, State.set_here, State.swap_set _ hij.symm,
      ones_append_true] at e
    rw [show 4 * (n + 1) + 1 = 1 + (1 + 1 + 1) + (4 * n + 1) by omega]
    exact e

theorem readUnary_exec (s : State) (hij : i ≠ j) (n : Nat) (rest : Bits)
    (hi : s.reg i = Codec.nat.put n ++ rest) :
    Executes (readUnary i j) s ((s.set i rest).set j (ones n ++ s.reg j))
      (4 * n + 3) := by
  rw [wire_unary] at hi
  have h := (readOnes_exec s hij n rest hi).seq (Executes.op _ (.pop i))
  simp only [Op.cost, Op.apply, State.set_other _ hij, State.set_here, List.tail_cons,
    State.swap_set _ hij.symm, State.set_set] at h
  rw [show 4 * n + 3 = 1 + (4 * n + 1) + 1 by omega]
  exact h

def prependUnary (i j : Nat) : Program :=
  .seq (.op (.push j false)) (transfer i j)

theorem prependUnary_exec (s : State) (hij : i ≠ j) (n : Nat) (hi : s.reg i = ones n) :
    Executes (prependUnary i j) s ((s.set i []).set j (Codec.nat.put n ++ s.reg j))
      (5 * n + 3) := by
  have h := (Executes.op s (.push j false)).seq
    (transfer_exec _ hij (ones n) (by simp [Op.apply, hij, hi]))
  simp only [Op.cost, Op.apply, ones_length, ones_reverse, State.swap_set _ hij.symm,
    State.set_set, State.set_here] at h
  rw [wire_unary, show 5 * n + 3 = 1 + 1 + (5 * n + 1) by omega]
  exact h

end GI.RAM
