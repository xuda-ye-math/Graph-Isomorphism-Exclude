module

public import GIMachine.WindowInput.Number
public import GIMachine.Window.Table

@[expose] public section

/-!
# List cell headers and the length of an encoded table

Cells in a stream have their constructor tag but no final nil marker.
This permits assembling a list in either direction.
-/

namespace GI.RAM.WindowInput

open Window Stacks GraphIso.TM

variable {α : Type*} (f : α → Bits)

def cell (a : α) := Codec.nat.put 11 ++ f a

def stream (xs : List α) := xs.flatMap (cell f)

theorem stream_nil : stream f [] = [] := rfl

theorem stream_cons (x : α) (xs : List α) :
    stream f (x::xs) = cell f x ++ stream f xs := rfl

theorem stream_single (x : α) : stream f [x] = cell f x := by
  rw [stream_cons,stream_nil,List.append_nil]

theorem stream_append (xs ys : List α) :
    stream f (xs ++ ys) = stream f xs ++ stream f ys := List.flatMap_append

theorem joined (xs : List α) :
    tagged 10 f xs = stream f xs ++ Codec.nat.put 10 := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [tagged_cons,stream_cons,cell,List.append_assoc,List.append_assoc,ih]

theorem stream_bound (xs : List α) (k : ℕ) (h : ∀ x ∈ xs, (f x).length ≤ k) :
    (stream f xs).length ≤ (12+k)*xs.length := by
  induction xs with
  | nil => simp [stream_nil]
  | cons x xs ih =>
    rw [stream_cons,cell,List.length_append,List.length_append,Codec.nat_length,
      List.length_cons,Nat.mul_succ,Nat.add_comm _ (12+k)]
    exact Nat.add_le_add (Nat.add_le_add_left (h x (List.mem_cons_self ..)) _)
      (ih fun y hy => h y (List.mem_cons_of_mem _ hy))

theorem numeral_bound (n : ℕ) : (numeral n).length ≤ 2*n+3 := by
  change (digits (toBits n) ++ Codec.nat.put 2).length ≤ _
  rw [List.length_append,Codec.nat_length]
  exact Nat.add_le_add_right
    ((digits_length (toBits n)).trans (Nat.mul_le_mul_left 2 (length_toBits_le n))) _

theorem row_bound (xs : List ℕ) (n : ℕ) (hl : xs.length = n) (h : ∀ x ∈ xs, x < n) :
    (row xs).length ≤ 16*(n+1)^2 := by
  have hb := stream_bound numeral xs.reverse (2*n+3) (fun x hx =>
    (numeral_bound x).trans (by have := h x (List.mem_reverse.mp hx); omega))
  rw [List.length_reverse,hl] at hb
  rw [row,joined,List.length_append,Codec.nat_length]
  nlinarith

theorem both_bound {n : ℕ} (p : Table n) : (both p).length ≤ 32*(n+1)^2 := by
  rw [both, List.length_append,show 32 = 16+16 from rfl,Nat.add_mul]
  exact Nat.add_le_add (row_bound _ _ (values_length p) (values_lt p))
    (row_bound _ _ (values_length p⁻¹) (values_lt p⁻¹))

def consTag (i : ℕ) := prepend i (Codec.nat.put 11)

def nilTag (i : ℕ) := prepend i (Codec.nat.put 10)

theorem consTag_run (i : ℕ) (s : State) :
    RunsTo (consTag i) s (s.set i (Codec.nat.put 11 ++ s.reg i)) 25 :=
  prepend_run i (Codec.nat.put 11) s

theorem nilTag_run (i : ℕ) (s : State) :
    RunsTo (nilTag i) s (s.set i (Codec.nat.put 10 ++ s.reg i)) 23 :=
  prepend_run i (Codec.nat.put 10) s

end GI.RAM.WindowInput
