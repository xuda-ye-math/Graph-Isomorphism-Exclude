module

public import GIReduce.LogSquared.Coordinates.Copies
public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Optional

@[expose] public section

/-!
# Keeping a slot whole or refining it by a table of lines
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section

variable [DecidableEq E] {W : Type} [AddCommGroup W] [Module E W]

def choice : Option (LineTable E V) → Pieces E V
  | none => identityPieces E V
  | some A => A.pieces

def Follows (e : V ≃ₗ[E] W) :
    Option (LineTable E V) → Option (LineTable E W) → Prop
  | none, none => True
  | some A, some B => A.Compatible B e
  | _, _ => False

variable {e : V ≃ₗ[E] W} {a : Option (LineTable E V)} {b : Option (LineTable E W)}

omit [DecidableEq E] in
theorem stable (h : Follows e a b) : a.isSome = b.isSome := by
  cases a <;> cases b <;> first | rfl | exact False.elim h

def select (h : Follows e a b) : (choice a).I → (choice b).I := by
  cases a with
  | none =>
    cases b with
    | none => exact id
    | some => exact False.elim h
  | some A =>
    cases b with
    | none => exact False.elim h
    | some B => exact LineTable.move (A := A) (B := B) (e := e) h

theorem select_zero (h : Follows e a b) (i : (choice a).I) (x : V) :
    (choice b).q (select h i) (e x) = 0 ↔ (choice a).q i x = 0 := by
  cases a with
  | none =>
    cases b with
    | none => exact map_eq_zero_iff e e.injective
    | some => exact False.elim h
  | some A =>
    cases b with
    | none => exact False.elim h
    | some B => exact (LineTable.move_sends (A := A) (B := B) (e := e) h i).iff_zero x

theorem unique_choice (i j : (choice a).I)
    (h : ∀ x, (choice a).q i x = 0 → (choice a).q j x = 0) : i = j := by
  cases a with
  | none => exact Subsingleton.elim (α := Unit) i j
  | some A => exact A.unique h

end

end GI.LogSquared.Coordinates

