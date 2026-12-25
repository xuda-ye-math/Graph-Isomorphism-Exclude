module

public import GIReduce.LogSquared.Coordinates.OrderedBlocks

@[expose] public section

/-! # Enumerate the letter positions by active slot and then by numerical letter -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models



variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]

namespace Row
variable (R : Row C)

variable (c : CoverFacts) (main : GI.CFSG)
    (O : SlotOrbit C.activePerm)

open scoped _root_.Classical


abbrev Marked := Σ b, Atoms.LetterType R.labels b

def letterAt (i : R.Big) (x : letters C i.val (R.compressed i)) : Option R.Marked :=
  if h : Atoms.pattern (R.labels i) x ≠ fun _ => false then
    let j : Atoms.Color := ⟨_,h⟩
    if k : 5 ≤ Fintype.card (Atoms.Atom (R.labels i) j) then
      some ⟨⟨i,⟨j,k⟩⟩,x,rfl⟩
    else none
  else none

def markedAt (i : C.activeSlots) : List R.Marked :=
  if h : R.large i then
    let a : R.Big := ⟨i,h⟩
    let _ := C.factorEq i
    (List.finRange (sample C i (R.compressed a)).points.length).filterMap (R.letterAt a)
  else []

def marks := C.activeRows.flatMap R.markedAt

theorem letterAt_self (b : Atoms.Key R.labels) (x : Atoms.LetterType R.labels b) :
    R.letterAt b.1 x.val = some ⟨b,x⟩ := by
  rcases b with ⟨i,⟨⟨f,h⟩,k⟩⟩
  change {x : letters C i.val (R.compressed i) // Atoms.pattern (R.labels i) x = f} at x
  rcases x with ⟨x,e⟩
  change Atoms.pattern (R.labels i) x = f at e
  subst f
  rw [letterAt,dite_eq_left h]
  exact dite_eq_left k

theorem marked (b : R.Marked) : b ∈ R.marks := by
  rcases b with ⟨⟨⟨i,h⟩,j⟩,x⟩
  refine List.mem_flatMap.mpr ⟨i,C.activeRows_spec.full _,?_⟩
  change R.large i at h
  rw [markedAt,dite_eq_left h]
  exact List.mem_filterMap.mpr ⟨x.val,List.mem_finRange _,R.letterAt_self _ x⟩

end Row

end GI.LogSquared.Coordinates.Native
end
