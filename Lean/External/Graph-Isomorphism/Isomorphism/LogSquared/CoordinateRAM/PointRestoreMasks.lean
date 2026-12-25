module

public import Isomorphism.LogSquared.CoordinateRAM.PointRestoreKernel
public import Isomorphism.LogSquared.CoordinateRAM.PointLightPadding
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Restore.Candidates

@[expose] public section

/-! # Read the support masks in the actual sublist order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.Position.Batches GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace PointBoard.Correction

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates Module
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq


open GI.RAM.ShortRead

variable {x : α → PointBoard} [∀ i, Fintype (x i).I] {r : α → ℕ}
    (h : ∀ i, LinearLayout (x i).A (x i).w (x i).u (r i) (x i).p) (main : ∀ _ : α, CFSG)
    (z : ∀ i, GeneratorCoset (x i).fixedGroup)


open GI.LogSquared.Positions.Mixed (limit level)

abbrev masks (a : PointBoard) (width : ℕ) :=
  candidates a.lights (limit width (level a.u))

abbrev frames (a : PointBoard) (z : GeneratorCoset a.fixedGroup) (width : ℕ) :=
  (roster a.D (inclusion a z) (tags a z)).frames (4*width)

omit [∀ i, Fintype (x i).I] in
theorem masks_visible (d : Names Γ x)
    (B : ∃ m, Num Γ m ∧ ∀ i, 2 ^ Fintype.card (x i).X ≤ m i)
    (p : Num Γ (fun i => limit (r i) (level (x i).u))) :
    Cover.Roster Γ (fun i => (x i).lightDeck) (fun i => masks (x i) (r i)) := by
  let A := fun i => (x i).lightDeck
  let l := fun i => masks (x i) (r i)
  have t := Cover.choices (A := fun i => RestoreRAM.reversed (A i))
    d.lightCount (d.lightPower B) p
  have v : Cover.Roster Γ (fun i => RestoreRAM.reversed (A i)) l :=
    Archive.Visible.congr t fun i =>
      (RestoreRAM.candidates_eq (x i).lights (A i).d.distinct _).symm
  apply Archive.visible (X := fun i => Finset (A i).X) (f := fun i => (A i).code) (l := l)
    (Archive.Visible.count v)
  exact (Archive.Visible.entries v).reverse.congr fun w => RestoreRAM.reverse_mask (A w.1) _

theorem menu_length (a : PointBoard) [Fintype a.I] (z : GeneratorCoset a.fixedGroup) (width : ℕ) :
    (menu a z width).length = (masks a width).length * (frames a z width).length :=
  List.length_product (masks a width) (frames a z width)

end PointBoard.Correction

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
