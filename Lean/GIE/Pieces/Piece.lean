module

public import GIE.Boundary.Merge
public import GIE.Model.Graphs
public import Mathlib.Logic.Equiv.Fintype

@[expose] public section

/-! # Marked induced pieces with a common ambient vertex set -/

noncomputable section
namespace GIE.Pieces

open GI GI.FiniteAlgebra.Transport GIE.Boundary GIE.Closure Equiv

variable {n b m : ℕ}

/-- Only the edges and colors in `inside` are tested. A permutation outside
the piece is a bookkeeping device and does not have to be an automorphism. -/
structure Piece (n : ℕ) where
  graph : SimpleGraph (Fin n)
  color : Fin n → Bits
  inside : Mark n
  mark : Mark n
  sub : mark ≤ inside

namespace Piece

variable {A B C : Piece n} {p q : Maps n}

structure Iso (A B : Piece n) (p : Maps n) : Prop where
  inside : MapsTo A.inside B.inside p
  mark : MapsTo A.mark B.mark p
  color : ∀ x, B.inside x → A.color (p x) = B.color x
  edge : ∀ x y, B.inside x → B.inside y →
    (A.graph.Adj (p x) (p y) ↔ B.graph.Adj x y)

theorem Iso.one (A : Piece n) : A.Iso A 1 :=
  ⟨fun _ => Iff.rfl,fun _ => Iff.rfl,fun _ _ => rfl,fun _ _ _ _ => Iff.rfl⟩

theorem Iso.mul (a : A.Iso B p) (c : B.Iso C q) : A.Iso C (p*q) :=
  ⟨a.inside.mul c.inside,a.mark.mul c.mark,
    fun x h => (a.color _ ((c.inside x).mpr h)).trans (c.color x h),
    fun x y h l => (a.edge _ _ ((c.inside x).mpr h) ((c.inside y).mpr l)).trans (c.edge x y h l)⟩

theorem Iso.symm (a : A.Iso B p) : B.Iso A p⁻¹ := by
  refine ⟨a.inside.symm,a.mark.symm,?_,?_⟩
  · intro x h
    simpa using (a.color _ ((a.inside.symm x).mpr h)).symm
  · intro x y h l
    simpa using (a.edge _ _ ((a.inside.symm x).mpr h) ((a.inside.symm y).mpr l)).symm

def maps (A B : Piece n) (b : ℕ) : Set (Maps b) :=
  {r | ∃ p, A.Iso B p ∧ Shows A.mark B.mark p r}

theorem maps_one (A : Piece n) : 1 ∈ A.maps A b :=
  ⟨1,Iso.one _,Shows.one _⟩

theorem maps_mul {r s : Maps b} (a : r ∈ A.maps B b) (c : s ∈ B.maps C b) :
    r*s ∈ A.maps C b := by
  obtain ⟨p,i,h⟩ := a
  obtain ⟨q,j,l⟩ := c
  exact ⟨p*q,i.mul j,h.mul l⟩

theorem maps_inv {r : Maps b} (a : r ∈ A.maps B b) : r⁻¹ ∈ B.maps A b := by
  obtain ⟨p,i,h⟩ := a
  exact ⟨p⁻¹,i.symm,h.symm⟩

theorem closed (A B : Piece n) (b : ℕ) : TernaryClosed (A.maps B b) := by
  intro r s t a h c
  exact maps_mul (maps_mul a (maps_inv h)) c

def interior (A : Piece n) : Mark n := fun x => A.inside x ∧ ¬A.mark x

theorem Iso.interior (a : A.Iso B p) : MapsTo A.interior B.interior p :=
  fun x => and_congr (a.inside x) (not_congr (a.mark x))

end Piece

end GIE.Pieces
