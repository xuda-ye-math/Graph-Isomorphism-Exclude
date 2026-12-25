module

public import GIMachine.Window.LogSquared.Invoke
public import GIModel.Codec
public import Workspace.Turing.Interface
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Consecutive memory and a unary wire for lists of cells

The unary format is used only at the interface. It must be priced using
the numerical bounds for the canonical input and reply, not merely the
logarithmic cost of an arbitrary program.
-/

namespace GI.Machine.ValueEntry

def bits (l : List ℕ) : Bits := l.flatMap Codec.unary

@[simp] theorem bits_nil : bits [] = [] := rfl

@[simp] theorem bits_cons (x : ℕ) (l : List ℕ) :
    bits (x::l) = List.replicate x true ++ false :: bits l := by
  simp [bits, Codec.unary]

def Slice (m : ℕ → ℕ) (a : ℕ) (l : List ℕ) :=
  ∀ (i : ℕ) (h : i < l.length), m (a+i) = l[i]

variable {m : ℕ → ℕ} {a b x : ℕ} {l t : List ℕ}

theorem split : Slice m a (x::l) ↔ m a = x ∧ Slice m (a+1) l := by
  constructor
  · intro h
    refine ⟨h 0 (by simp),fun i hi => ?_⟩
    rw [show a+1+i = a+(i+1) by omega]
    exact h (i+1) (by simpa)
  · rintro ⟨h,h'⟩ (_|i) hi
    · exact h
    · rw [show a+(i+1) = a+1+i by omega]
      exact h' i (by simpa using hi)

theorem append : Slice m a (l ++ t) ↔ Slice m a l ∧ Slice m (a+l.length) t := by
  induction l generalizing a with
  | nil => simp [Slice]
  | cons x l ih =>
    simp only [List.cons_append, split, ih, List.length_cons, and_assoc]
    rw [show a+1+l.length = a+(l.length+1) by omega]

theorem Slice.keep (h : Slice m a l) (hb : b < a ∨ a+l.length ≤ b) (v : ℕ) :
    Slice (Function.update m b v) a l := by
  intro i hi
  rw [Function.update_of_ne (by omega : a+i ≠ b)]
  exact h i hi

theorem Slice.push (h : Slice m a l) (v : ℕ) :
    Slice (Function.update m (a+l.length) v) a (l ++ [v]) := by
  rw [append, split]
  exact ⟨h.keep (Or.inr le_rfl) _, Function.update_self .., by simp [Slice]⟩

def digits (x : Bits) := x.map Bool.toNat

theorem load (x : Bits) : Slice (Turing.rawInput x) 1 (digits x) := by
  intro i hi
  simp only [digits, List.length_map] at hi
  simp [Turing.rawInput, digits, List.getD, hi, Nat.add_comm 1 i]
  cases x[i] <;> rfl

theorem dump {x : Bits} (h : Slice m (a+1) (digits x)) (ha : m a = x.length) :
    Turing.rawOutput m a = x := by
  apply List.ext_getElem
  · simp [Turing.rawOutput, ha]
  intro i hi hi'
  have he := h i (by simpa [digits])
  simp only [digits, List.getElem_map] at he
  simp only [Turing.rawOutput, List.getElem_map, List.getElem_range, he]
  cases x[i] <;> decide

end GI.Machine.ValueEntry
