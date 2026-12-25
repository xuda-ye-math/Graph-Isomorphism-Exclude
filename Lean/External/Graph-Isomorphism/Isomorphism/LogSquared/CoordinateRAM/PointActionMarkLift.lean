module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkRankTable
public import Isomorphism.LogSquared.CoordinateRAM.PointActionLiftAlphabet
public import Isomorphism.LogSquared.CoordinateRAM.PointAlphabet

@[expose] public section

/-! # Realize a recovered board permutation in the slot stabilizer -/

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

open PositionTape
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b))
    (j : ∀ b, (frame (y b) (i b)).R.Big)
    (hj : Spectral.At Γ (fun b => (y b).D.activeRows) (fun b => (j b).val))
    (g : ∀ b, (branch (y b) (i b)).Actor)

include h hj in
theorem realizeMark
    (ht : Scan.Table Γ (k := fun b => (frame (y b) (i b)).width (j b))
      (fun b => (branch (y b) (i b)).restored (g b) (j b))) :
    ∃ u : ∀ b, (y b).D.slotFix (j b).val,
      Scan.Table Γ (fun b => (y b).act (u b).val) ∧
      ∀ b, letterPerm (y b).D (j b).val ((frame (y b) (i b)).R.compressed (j b)) (u b) =
        (branch (y b) (i b)).restored (g b) (j b) := by
  let a := fun b => (j b).val
  let hc := fun b => (frame (y b) (i b)).R.compressed (j b)
  have n := letterCount (layers h) a hj h.degree hc
  refine liftAlphabet h a hj hc n (alphabet h a hj hc) _ ht ?_
  intro b
  let r := (frame (y b) (i b)).R
  exact r.observed_lift _ _ (r.observedLetters ((branch (y b) (i b)).projected (g b)) (j b))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
