module

public import GIE.Pieces.Piece

@[expose] public section

/-! # Connected children and their attachments to the core -/

noncomputable section
namespace GIE.Pieces

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

open GIE.Machine

structure Cut (n : ℕ) where
  piece : Piece n
  core : Mark n
  seed : piece.mark ≤ core
  sub : core ≤ piece.inside

namespace Cut

variable (A : Cut n)

def rest : Mark n := fun x => A.piece.inside x ∧ ¬A.core x

def edge (x y : Fin n) := A.rest x ∧ A.rest y ∧ A.piece.graph.Adj x y

instance : Std.Symm A.edge := ⟨fun _ _ h => ⟨h.2.1,h.1,h.2.2.symm⟩⟩

def joined := Relation.ReflTransGen A.edge

theorem reach (x : Fin n) : ∃ y, A.joined x y := ⟨x,.refl⟩

def tag (x : Fin n) := Machine.first (A.reach x)

theorem joins (x : Fin n) : A.joined x (A.tag x) := first_hit (A.reach x)

variable {A} {x y i : Fin n}

theorem joined.swap (h : A.joined x y) : A.joined y x :=
  Relation.ReflTransGen.stdSymm.symm _ _ h

theorem joined.more {z} (h : A.joined x y) (g : A.joined y z) : A.joined x z :=
  Relation.ReflTransGen.trans h g

theorem joined.rest (h : A.joined x y) (u : A.rest x) : A.rest y := by
  induction h with
  | refl => exact u
  | tail _ e _ => exact e.2.1

theorem joined.tag_eq (h : A.joined x y) : A.tag x = A.tag y := by
  have e : A.joined x = A.joined y :=
    funext fun _ => propext ⟨h.swap.more,h.more⟩
  unfold tag
  congr 1

theorem tag_eq : A.tag x = A.tag y ↔ A.joined x y := by
  refine ⟨fun h => ?_,joined.tag_eq⟩
  have a := A.joins x
  rw [h] at a
  exact a.more (A.joins y).swap

def first (A : Cut n) : Mark n := fun i => A.rest i ∧ A.tag i = i

def field (A : Cut n) (i : Fin n) : Mark n := fun x => A.rest x ∧ A.tag x = i

def rim (A : Cut n) (i : Fin n) : Mark n :=
  fun x => A.core x ∧ ∃ y, A.field i y ∧ A.piece.graph.Adj x y

def child (A : Cut n) (i : Fin n) : Piece n where
  graph := A.piece.graph
  color := A.piece.color
  inside x := A.field i x ∨ A.rim i x
  mark := A.rim i
  sub _ := Or.inr

theorem owner (u : A.rest x) : A.first (A.tag x) :=
  ⟨(A.joins x).rest u,(A.joins x).tag_eq.symm⟩

theorem field_live (u : A.field i x) : A.first i := u.2 ▸ owner u.1

theorem child_interior (A : Cut n) (i : Fin n) : (A.child i).interior = A.field i := by
  ext x
  exact ⟨fun h => h.1.resolve_right h.2,fun u => ⟨.inl u,fun r => u.1.2 r.1⟩⟩

theorem child_inside (A : Cut n) (i : Fin n) : (A.child i).inside ≤ A.piece.inside :=
  fun x h => h.elim (fun e => e.1.1) (fun e => A.sub x e.1)

theorem adjacent (u : A.rest x) (v : A.rest y) (e : A.piece.graph.Adj x y) :
    A.tag x = A.tag y := tag_eq.mpr (.single ⟨u,v,e⟩)

end Cut

end GIE.Pieces
