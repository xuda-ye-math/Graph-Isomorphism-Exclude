module

public import Isomorphism.LogSquared.CoordinateRAM.CornerUnit
public import Isomorphism.LogSquared.CoordinateRAM.LineBlocks
public import GIReduce.LogSquared.Coordinates.AxisConjugate
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Action

@[expose] public section

/-! # Transport algebra units along the displayed orbit representatives -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

theorem firstUnits : ReadsFirstUnits := by
  intro α Γ y h a ha r s hr hs
  let d := layers h
  let k := fun i => Physical.first (y i).D (a i)
  obtain ⟨hk,hg⟩ := orbitData d a ha
  let _ : ∀ i, Nontrivial ((y i).D.movingSpace (k i)) :=
    fun i => SlotFrame.positive (y i).D (k i)
  have hx := CornerPlay.readUnit (slotRing d k hk) (slotDim d k hk) (slotSpace d k hk)
    (fun i => SlotFrame.column (y i).D (k i)) r s hr hs
  let T := fun i => Physical.baseUnit (y i).D (k i) (r i) (s i)
  have ht := slotPush d k hk T hx
  have w := h.data.conjugateRow (fun i => (y i).view)
    (fun i => (orbits (y i).D).transport (a i)) hg
    (fun i => SlotFrame.rep (y i).D (k i) (T i)) ht
  apply d.nativeTable (fun i => Physical.firstUnit (y i).D (a i) (r i) (s i))
  apply Word.congr w
  intro i
  exact congrArg (Elimination.row (y i).N.coords.endomorphisms.tests)
    (Physical.transportedUnit (y i).D (a i) (r i) (s i)).symm

theorem allLineBlocks : ReadsLineBlocks := lineBlocks firstUnits

theorem readProjectors : ReadsProjectors :=
  fromLocal (readsLocal compressedBlocks allLineBlocks)

theorem render_from_lines (lines : ReadsLines) : Renders :=
  render_projected lines readProjectors

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
