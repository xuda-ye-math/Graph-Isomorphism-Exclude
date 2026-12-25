module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionGridAddr

@[expose] public section

/-! # Supply the actual grid source query over every extended tape -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.LabelScheme
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule
open scoped _root_.Classical


open GI.FiniteAlgebra GI.Vector.Affine PointBoard
open GI.FiniteAlgebra.ExtensionRows
open scoped TensorProduct
namespace JobTape
open GI.Vector.Coordinates GI.Vector.Coordinates.Decompose.Effective
open PointBoard.RosterRead PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))


variable (g : ∀ b, Tape.Element (ambientBoard (y b) (i b)))
    (hg : AmbientView Γ (fun b => ambientBoard (y b) (i b)) g)

include h hi hg in
theorem gridSources :
    TensorEntry.Sources (fun b => (tensorGrid (y b) (i b) (g b)).hl)
      (fun b => (tensorGrid (y b) (i b) (g b)).M)
      (fun b => (tensorGrid (y b) (i b) (g b)).g) Γ := by
  intro β Δ e inc x hx
  let z := fun t => gridSlot (y (e t)) (i (e t)) (g (e t)) (x t)
  have hz : SlotKnown Δ (fun t => y (e t)) z :=
    Num.congr hx fun t => slot_index (y (e t)) (i (e t)) (g (e t)) (x t)
  have q := readSource (h.pull e inc) (fun t => i (e t)) (hi.weaken inc)
    z hz (fun t => g (e t)) (hg.pull inc)
  exact Num.congr q fun t => (source_index (y (e t)) (i (e t)) (g (e t)) (x t)).symm

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
