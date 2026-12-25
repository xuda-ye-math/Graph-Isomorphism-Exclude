module

public import Isomorphism.LogSquared.CoordinateRAM.PointBand
public import GIMachine.Quartic.Affine.Spectral.Index

@[expose] public section

/-! # Decode each position as a displayed active slot and an optional letter -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open RowPoints
open scoped _root_.Classical

namespace PositionTape
variable {z : α → Input}

open GI.RAM.Quartic

abbrev Input.Row (u : Input) := u.R.Rows u.c u.main u.O

def Input.origin (u : Input) : u.Row → u.C.activeSlots :=
  Sum.elim (u.R.underlying u.c u.main u.O) (fun j => j.1.1.val)

def Input.tag (u : Input) : u.Row → ℕ :=
  Sum.elim (fun _ => 0) (fun j => j.2.val.val+1)

theorem Input.decode (u : Input) (j : u.Row) :
    u.code j = label (activeId (C := u.C) (u.origin j)).val (u.tag j) := by
  cases j <;> rfl

structure Site (Γ : Formula.Context α) (z : α → Input) (r : ∀ i, (z i).Row) : Prop where
  slot : Spectral.At Γ (fun i => (z i).slots) (fun i => (z i).origin (r i))
  tag : Num Γ (fun i => (z i).tag (r i))

theorem readCode (r : ∀ i, (z i).Row) (h : Word Γ (fun i => (z i).code (r i))) :
    Site Γ z r := by
  have a := h.congr fun i => (z i).decode (r i)
  refine ⟨⟨fun i => activeId (C := (z i).C) ((z i).origin (r i)),
    a.headField.congr fun _ => field_zero _ _,fun _ => get_activeId _⟩,?_⟩
  apply (a.field (Num.const _ 1)).congr
  intro i
  dsimp only [label]
  rw [show 1 = 0+1 from rfl,field_succ,field_zero]

namespace Positions
variable (h : Positions Γ z)
include h

theorem count : Num Γ (fun i => (z i).sites.length) :=
  Archive.Visible.count (l := fun i => (z i).sites) (f := fun i => (z i).code) h

theorem get (j : ∀ i, Fin (z i).sites.length) (hj : Num Γ (fun i => (j i).val)) :
    Site Γ z (fun i => (z i).sites.get (j i)) :=
  readCode (z := z) _ (Archive.Visible.get (l := fun i => (z i).sites)
    (f := fun i => (z i).code) h j hj)

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Positions Δ (fun i => z (e i)) :=
  Archive.Visible.pull (l := fun i => (z i).sites) (f := fun i => (z i).code) h e inc.port inc.value

end Positions
end PositionTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
