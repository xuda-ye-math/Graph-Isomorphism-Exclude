module

public import GIMachine.Encoding.Unary

@[expose] public section

/-!
# Sequential access to a stream of unary fields

The loop used here consumes the index. The final read overwrites it with
the selected field. The exact cost depends on the actual prefix length.
-/

namespace GI.RAM

def skipOnes (i : Nat) : Program := .loop (.top i) (.op (.pop i))

def skipUnary (i : Nat) : Program := .seq (skipOnes i) (.op (.pop i))

def fields (xs : List Nat) : Bits := xs.flatMap Codec.nat.put

def skipFields (i j : Nat) : Program :=
  .loop (.nonempty j) (.seq (skipUnary i) (.op (.pop j)))

def fetchField (i j : Nat) : Program := .seq (skipFields i j) (readUnary i j)

variable {i j : Nat}

@[simp] theorem fields_nil : fields [] = [] := rfl

@[simp] theorem fields_cons (a : Nat) (xs : List Nat) :
    fields (a :: xs) = Codec.nat.put a ++ fields xs := rfl

theorem length_le_fields (xs : List Nat) : xs.length ≤ (fields xs).length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.length_cons, fields_cons, List.length_append, Codec.nat_length]
    omega

theorem skipOnes_exec (s : State) (n : Nat) (rest : Bits)
    (hi : s.reg i = ones n ++ false :: rest) :
    Executes (skipOnes i) s (s.set i (false :: rest)) (2*n + 1) := by
  induction n generalizing s with
  | zero =>
    simp only [ones_zero, List.nil_append] at hi
    rw [s.set_eq hi]
    exact .loop_stop (by simp [Test.eval, hi])
  | succ n ih =>
    rw [ones_succ, List.cons_append] at hi
    have h := Executes.loop_step (b := .top i) (by simp [Test.eval, hi])
      (Executes.op s (.pop i)) (ih _ (by simp [Op.apply, hi]))
    simp only [Op.apply, Op.cost, State.set_set] at h
    rw [show 2*(n+1)+1 = 1 + 1 + (2*n+1) by omega]
    exact h

theorem skipUnary_exec (s : State) (n : Nat) (rest : Bits)
    (hi : s.reg i = Codec.nat.put n ++ rest) :
    Executes (skipUnary i) s (s.set i rest) (2*n + 3) := by
  rw [wire_unary] at hi
  have h := (skipOnes_exec s n rest hi).seq (Executes.op _ (.pop i))
  simp only [Op.apply, Op.cost, State.set_here, List.tail_cons, State.set_set] at h
  rw [show 2*n+3 = 1 + (2*n+1) + 1 by omega]
  exact h

theorem skipFields_exec (s : State) (hij : i ≠ j) (xs : List Nat) (rest : Bits)
    (hi : s.reg i = fields xs ++ rest) (hj : s.reg j = ones xs.length) :
    Executes (skipFields i j) s ((s.set i rest).set j [])
      (2 * (fields xs).length + 4 * xs.length + 1) := by
  induction xs generalizing s with
  | nil =>
    simp only [fields_nil, List.nil_append] at hi
    change s.reg j = [] at hj
    rw [s.set_eq hi, s.set_eq hj]
    exact .loop_stop (by simp [Test.eval, hj])
  | cons n xs ih =>
    rw [fields_cons, List.append_assoc] at hi
    rw [List.length_cons, ones_succ] at hj
    have h := Executes.loop_step (b := .nonempty j) (by simp [Test.eval, hj])
      ((skipUnary_exec s n _ hi).seq (Executes.op _ (.pop j)))
      (ih _ (by simp [Op.apply, hij]) (by simp [Op.apply, hij.symm, hj]))
    simp only [Op.apply, Op.cost, State.set_set, State.swap_set _ hij.symm] at h
    rw [fields_cons, List.length_append, Codec.nat_length, List.length_cons]
    rw [show 2 * (n + 1 + (fields xs).length) + 4 * (xs.length + 1) + 1 =
      1 + (1 + (2 * n + 3) + 1) + (2 * (fields xs).length + 4 * xs.length + 1) by omega]
    exact h

theorem fetchField_exec (s : State) (hij : i ≠ j) (xs : List Nat) (a : Nat) (rest : Bits)
    (hi : s.reg i = fields xs ++ (Codec.nat.put a ++ rest)) (hj : s.reg j = ones xs.length) :
    Executes (fetchField i j) s ((s.set i rest).set j (ones a))
      (2 * (fields xs).length + 4 * xs.length + 4*a + 5) := by
  have h := (skipFields_exec s hij xs _ hi hj).seq
    (readUnary_exec _ hij a rest (by simp [hij]))
  simp only [State.set_here, List.append_nil, State.swap_set _ hij.symm, State.set_set] at h
  rw [show 2 * (fields xs).length + 4 * xs.length + 4*a + 5 =
    1 + (2 * (fields xs).length + 4 * xs.length + 1) + (4 * a + 3) by omega]
  exact h

end GI.RAM
