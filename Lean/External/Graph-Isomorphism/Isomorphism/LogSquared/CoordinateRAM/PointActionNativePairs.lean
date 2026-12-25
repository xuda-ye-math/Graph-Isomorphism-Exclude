module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionUnitCoefficients

@[expose] public section

/-! # Supply the matrix-unit queries on the native grid under every tape extension -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.LogSquared.Classical.Twist.Data GI.FiniteAlgebra Module
open GI.Vector.Coordinates.Decompose.Effective GI.Vector.Affine
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace SampleChart
open GI.RAM.Quartic GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.Vector.Source GI.RAM.First.Quartic.Inflation.Affine
open GI.FiniteAlgebra.ExtensionRows
open scoped _root_.Classical
variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))



open JobTape PointBoard

set_option maxHeartbeats 600000 in
include h hi in
theorem nativePairs (read : ReadsUnits)
    (g : ∀ b, Tape.Element (ambientBoard (y b) (i b))) :
    TensorEntry.Pairs (fun b => (tensorGrid (y b) (i b) (g b)).active)
      (fun b => (tensorGrid (y b) (i b) (g b)).basis)
      (fun b => (tensorGrid (y b) (i b) (g b)).hl) Γ
      (fun b => (y b).D.scalarBasis) := by
  intro β Δ u inc j hj k hk γ Θ e he
  exact unitCoefficients (h.pull _ inc) (fun b => i (u b)) (hi.weaken inc) j k hj hk read he

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
