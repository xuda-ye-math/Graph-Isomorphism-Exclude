module

public import GIMachine.Stacks.Branch
public import Mathlib.Data.Fintype.EquivFin

@[expose] public section

/-!
# Coding a finite alphabet on a bit stack

Each letter has a unary code terminated by a zero. Reading one
letter consumes exactly that code and leaves the suffix untouched.
The empty stack and a nonempty stack have distinct branches.
-/

noncomputable section

namespace GI.RAM.Stacks

structure Book (X : Type) where
  width : ℕ
  index : X ≃ Fin width

namespace Book

variable {X : Type} (b : Book X)

def ofFinite (X : Type) [Finite X] : Book X := by
  let _ := Fintype.ofFinite X
  exact ⟨_,Fintype.equivFin X⟩

def letter (x : X) : Bits := Codec.nat.put (b.index x).val

def pack (u : List X) := u.flatMap b.letter

@[simp] theorem pack_nil : b.pack [] = [] := rfl

@[simp] theorem pack_cons (x : X) (u : List X) :
    b.pack (x::u) = b.letter x ++ b.pack u := rfl

theorem unroll (x : X) (w : Bits) :
    b.letter x ++ w = ones (b.index x).val ++ false :: w :=
  wire_unary _ _

theorem letter_ne (x : X) (w : Bits) : b.letter x ++ w ≠ [] := by
  rw [unroll]
  simp

theorem letter_limit (x : X) : (b.letter x).length ≤ b.width := by
  have h := congrArg List.length (b.unroll x [])
  simp only [List.append_nil,List.length_append,ones_length,List.length_cons,
    List.length_nil,Nat.zero_add] at h
  rw [h]
  exact (b.index x).isLt

theorem limit (u : List X) : (b.pack u).length ≤ b.width * u.length := by
  induction u with
  | nil => simp
  | cons x xs ih =>
    rw [pack_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (b.letter_limit _)

def read (i : ℕ) (f : X → Program) : Program :=
  branch i b.width fun j => if h : j < b.width then f (b.index.symm ⟨j,h⟩) else .skip

variable {i : ℕ} {f : X → Program} {s t : State} {x : X} {w : Bits}

theorem read_run (hs : s.reg i = b.letter x ++ w)
    (h : Straight (f x) (s.set i w) t) : Straight (b.read i f) s t := by
  rw [b.unroll] at hs
  apply branch_run (b.index x).isLt hs
  rw [dite_eq_left (b.index x).isLt,Fin.eta,Equiv.symm_apply_apply]
  exact h

def take (i : ℕ) (q : Option X → Program) : Program :=
  .branch (.empty i) (q none) (b.read i fun a => q (some a))

theorem take_run {q : Option X → Program} {u : List X} (hs : s.reg i = b.pack u)
    (h : Straight (q u.head?) (s.set i (b.pack u.tail)) t) :
    Straight (b.take i q) s t := by
  cases u with
  | nil =>
    refine .yes (by simp [Test.eval,hs]) ?_
    change Straight _ (s.set i (b.pack [])) t at h
    rwa [s.set_eq hs] at h
  | cons a u =>
    have hn : (b.pack (a::u)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff,pack_cons]
      exact b.letter_ne _ _
    refine .no (by simp only [Test.eval,hs,hn]) ?_
    exact b.read_run (x := a) (w := b.pack u) hs h

def inspect (i : ℕ) (q : Option X → Program) : Program :=
  b.take i fun
    | none => q none
    | some a => .seq (prepend i (b.letter a)) (q (some a))

theorem inspect_run {q : Option X → Program} {u : List X} (hs : s.reg i = b.pack u)
    (h : Straight (q u.head?) s t) : Straight (b.inspect i q) s t := by
  apply b.take_run hs
  cases u with
  | nil =>
    change Straight _ (s.set i (b.pack [])) t
    rwa [s.set_eq hs]
  | cons a u =>
    refine (prepend_run i (b.letter a) _).seq ?_
    rw [State.set_here,State.set_set]
    change Straight _ (s.set i (b.pack (a::u))) t
    rwa [s.set_eq hs]

end Book

end GI.RAM.Stacks
