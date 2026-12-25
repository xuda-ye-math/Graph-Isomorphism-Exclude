module

public import GIE.Model.Graphs
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Tactic.FinCases

@[expose] public section

/-! # The opening example with four pages and a central edge -/

noncomputable section
namespace GIE.Example

open Equiv SimpleGraph

abbrev EndPoint := Fin 2
abbrev Page := Fin 4
abbrev Role := Fin 3
abbrev Vertex := EndPoint ⊕ (Page × Role)

/-- Role 0 is the vertex carrying the leaf, role 1 its neighbor on the path,
and role 2 the leaf itself. -/
def color (r : ℕ) (i : Page) : EndPoint := if i.val < r then 0 else 1

def meets (r : ℕ) (a : EndPoint) (x : Page × Role) :=
  (x.2 = 0 ∧ a = color r x.1) ∨ (x.2 = 1 ∧ a ≠ color r x.1)

def edge (r : ℕ) : Vertex → Vertex → Prop
  | .inl a,.inl b => a ≠ b
  | .inl a,.inr x => meets r a x
  | .inr x,.inl a => meets r a x
  | .inr x,.inr y => x.1 = y.1 ∧ x.2 ≠ y.2 ∧ (x.2 = 0 ∨ y.2 = 0)

def book (r : ℕ) : SimpleGraph Vertex where
  Adj := edge r
  symm := ⟨by
    rintro (x|x) (y|y) h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm,h.2.1.symm,h.2.2.symm⟩⟩
  loopless := ⟨by rintro (a|x) h; exact h rfl; exact h.2.1 rfl⟩

instance (r : ℕ) : DecidableRel (book r).Adj := by
  intro x y
  change Decidable (edge r x y)
  cases x <;> cases y <;> simp only [edge,meets] <;> infer_instance

def role : Vertex → ℕ
  | .inl _ => 5
  | .inr x => 3 - x.2.val

def Degrees (r : ℕ) := ∀ v, (book r).degree v = role v

instance (r : ℕ) : Decidable (Degrees r) := by unfold Degrees; infer_instance

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1200000 in
theorem degrees : Degrees 1 ∧ Degrees 2 ∧ Degrees 3 := by decide +kernel

variable {r s : ℕ}

theorem roles (a : Degrees r) (b : Degrees s) (f : book r ≃g book s) (v : Vertex) :
    role (f v) = role v := by rw [← b,← a,f.degree_eq]

end GIE.Example
