module

public import Isomorphism.LogSquared.CoordinateRAM.PointRead
public import Isomorphism.LogSquared.CoordinateRAM.PointRows
public import Isomorphism.LogSquared.CoordinateRAM.SignalAction

@[expose] public section

/-! # A slot and an optional positive letter rank determine a position -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical


def root : R.Rows c main O → C.activeSlots :=
  Sum.elim (R.underlying c main O) (fun j => j.1.1.val)

def number : R.Rows c main O → ℕ :=
  Sum.elim (fun _ => 0) (fun j => j.2.val.val+1)

theorem marked_inj (a b : R.Marked) (h : a.1.1.val = b.1.1.val)
    (e : a.2.val.val = b.2.val.val) : a = b := by
  rcases a with ⟨⟨i,u⟩,x⟩
  rcases b with ⟨⟨j,v⟩,y⟩
  have hij : i = j := Subtype.ext h
  subst j
  have he : x.val = y.val := Fin.ext e
  exact Option.some.inj ((R.letterAt_self ⟨i,u⟩ x).symm.trans
    ((congrArg (R.letterAt i) he).trans (R.letterAt_self ⟨i,v⟩ y)))

theorem same_position (a b : R.Rows c main O) :
    a = b ↔ root R c main O a = root R c main O b ∧
      number R c main O a = number R c main O b := by
  refine ⟨fun h => by subst b; exact ⟨rfl,rfl⟩,?_⟩
  rintro ⟨h,e⟩
  cases a <;> cases b
  · exact congrArg Sum.inl ((R.underlying c main O).injective h)
  · exact (Nat.succ_ne_zero _ e.symm).elim
  · exact (Nat.succ_ne_zero _ e).elim
  · exact congrArg Sum.inr (marked_inj R _ _ h (Nat.succ.inj e))

variable (g : R.here c main O)

theorem mark_fixed (i : R.Big) : C.activePerm g.val.val i.val = i.val :=
  R.split.fixed R.labels R.J R.q (R.intoBranch c main O g) i

theorem mark_move (b : Atoms.Key R.labels) (x : Atoms.LetterType R.labels b) :
    ((R.atom c main O b g).val⁻¹ x).val =
      letterMove C g.val.val b.1.val b.1.val (mark_fixed R c main O g b.1)
        (R.compressed b.1) (R.compressed b.1) x.val := by
  rw [← R.local_inverse g.val _ _ (mark_fixed R c main O g b.1)]
  rfl

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
