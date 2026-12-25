module

public import GIMachine.Graph.Rooted.Formula.Read
public import GIMachine.Graph.Rooted.Formula.Arithmetic

@[expose] public section

/-!
# Total skipping in a unary stream

Running out of input during a skip is harmless. The cost charges for
each requested field and each bit actually encountered. There is no
assumption of successful parsing.
-/

namespace GI.RAM.Formula

/-- The suffix starting with the first zero, or the empty word. -/
def marker : Bits → Bits
  | [] => []
  | true :: w => marker w
  | false :: w => false :: w

def afterFields (w : Bits) : ℕ → Bits
  | 0 => w
  | i+1 => afterFields (marker w).tail i

theorem marker_length (w : Bits) : (marker w).length ≤ w.length := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons b w ih =>
    cases b with
    | false => exact Nat.le_refl _
    | true => exact ih.trans (Nat.le_succ _)

theorem marker_put (a : ℕ) (w : Bits) : marker (Codec.nat.put a ++ w) = false :: w := by
  rw [wire_unary]
  induction a with
  | zero => rfl
  | succ a ih => rw [ones_succ, List.cons_append, marker, ih]

theorem marker_ones (a : ℕ) : marker (ones a) = [] := by
  induction a with
  | zero => rfl
  | succ a ih => rw [ones_succ, marker, ih]

theorem unary_cases (w : Bits) : (∃ a, w = ones a) ∨ ∃ a t, w = Codec.nat.put a ++ t := by
  induction w with
  | nil => exact .inl ⟨0, rfl⟩
  | cons b w ih =>
    cases b with
    | false => exact .inr ⟨0, w, rfl⟩
    | true =>
      rcases ih with ⟨a, rfl⟩ | ⟨a, t, rfl⟩
      · exact .inl ⟨a+1, (ones_succ _).symm⟩
      · exact .inr ⟨a+1, t, by rw [wire_unary, wire_unary, ones_succ, List.cons_append]⟩

@[simp] theorem field_ones (a i : ℕ) : field (ones a) i = 0 := by
  have e : Codec.nat.read (ones a) = none := by
    change Codec.readUnary (ones a) = none
    induction a with
    | zero => rfl
    | succ a ih => rw [ones_succ, Codec.readUnary, ih]; rfl
  cases i <;> simp [field, readField, e]

theorem field_afterFields (w : Bits) (i : ℕ) :
    field (afterFields w i) 0 = field w i := by
  induction i generalizing w with
  | zero => rfl
  | succ i ih =>
    rw [afterFields, ih]
    rcases unary_cases w with ⟨a, rfl⟩ | ⟨a, t, rfl⟩
    · rw [marker_ones, List.tail_nil, field_nil, field_ones]
    · rw [marker_put, List.tail_cons, field_succ]

theorem field_head (w : Bits) :
    field w 0 = if marker w = [] then 0 else w.length - (marker w).length := by
  rcases unary_cases w with ⟨a, rfl⟩ | ⟨a, t, rfl⟩
  · rw [field_ones, marker_ones, ite_eq_left rfl]
  · rw [field_zero, marker_put, ite_eq_right (List.cons_ne_nil _ _), List.length_append,
      Codec.nat_length, List.length_cons]
    omega

variable {i j : ℕ} {s : State}

theorem skipOnes_run (w : Bits) (h : s.reg i = w) :
    RunsTo (skipOnes i) s (s.set i (marker w)) (2*w.length+1) := by
  induction w generalizing s with
  | nil =>
    rw [marker, s.set_eq h]
    exact (Executes.loop_stop (by simp [Test.eval, h])).within
  | cons b w ih =>
    cases b with
    | false =>
      rw [marker, s.set_eq h]
      exact (Executes.loop_stop (by simp [Test.eval, h])).within.mono (by omega)
    | true =>
      have pop : Executes (.op (.pop i)) s (s.set i w) 1 := by
        simpa [Op.apply, Op.cost, h] using Executes.op s (.pop i)
      have result := RunsTo.loop_step (b := .top i) (by simp [Test.eval, h])
        pop.within (ih (State.set_here ..))
      rw [State.set_set] at result
      rw [marker, List.length_cons]
      exact result.mono (by omega)

theorem skipUnary_run (w : Bits) (h : s.reg i = w) :
    RunsTo (skipUnary i) s (s.set i (marker w).tail) (2*w.length+3) := by
  have run := (skipOnes_run w h).seq (Executes.op _ (.pop i)).within
  rw [Op.apply, Op.cost, State.set_here, State.set_set] at run
  exact run.mono (by omega)

theorem afterFields_length (w : Bits) (k : ℕ) : (afterFields w k).length ≤ w.length := by
  induction k generalizing w with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [afterFields]
    apply (ih _).trans
    rw [List.length_tail]
    exact (Nat.sub_le _ _).trans (marker_length w)

theorem skipFields_run (hij : i ≠ j) (w : Bits) (k : ℕ)
    (hi : s.reg i = w) (hj : s.reg j = ones k) :
    RunsTo (skipFields i j) s ((s.set i (afterFields w k)).set j [])
      (k*(2*w.length+6)+1) := by
  induction k generalizing w s with
  | zero =>
    change s.reg j = [] at hj
    rw [afterFields, s.set_eq hi, s.set_eq hj, Nat.zero_mul]
    exact (Executes.loop_stop (by simp [Test.eval, hj])).within
  | succ k ih =>
    rw [ones_succ] at hj
    have pop : Executes (.op (.pop j)) (s.set i (marker w).tail)
        ((s.set i (marker w).tail).set j (ones k)) 1 := by
      simpa [Op.apply, Op.cost, hij.symm, hj] using
        Executes.op (s.set i (marker w).tail) (.pop j)
    have run := RunsTo.loop_step (b := .nonempty j) (by simp [Test.eval, hj])
      ((skipUnary_run w hi).seq pop.within)
      (ih (marker w).tail (by simp [hij]) (State.set_here ..))
    rw [State.swap_set _ hij.symm, State.set_set, State.set_set] at run
    rw [afterFields, Nat.succ_mul]
    have le : (marker w).tail.length ≤ w.length := by
      rw [List.length_tail]
      exact (Nat.sub_le _ _).trans (marker_length w)
    have cost := Nat.mul_le_mul_left k (Nat.add_le_add_right (Nat.mul_le_mul_left 2 le) 6)
    exact run.mono (by omega)

end GI.RAM.Formula
