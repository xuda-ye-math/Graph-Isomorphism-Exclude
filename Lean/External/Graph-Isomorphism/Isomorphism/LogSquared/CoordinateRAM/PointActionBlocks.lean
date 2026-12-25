module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionPhysical

@[expose] public section

/-! # Multiply the displayed active matrices with the prescribed spectral line factors -/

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



variable (A : ∀ b a, Physical.ActiveEnd (y b).D a)

def ActiveTables (Γ : Formula.Context α) {y : α → ChiefJob}
    (A : ∀ b a, Physical.ActiveEnd (y b).D a) : Prop :=
  let n := fun b => (y b).D.activeRows.length
  BlockTable (Γ.bindFin n) (y := fun z => y z.1)
    (fun z => (y z.1).D.activeRows.get z.2)
    (fun z => A z.1 ((y z.1).D.activeRows.get z.2))

include h hi in
theorem ambientTable (t : ActiveTables Γ (y := y) A) :
    Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.fourthRows)
      (fun b => LinearMap.toMatrixAlgEquiv (y b).N.ambientFourthBasis
        (Physical.projector (y b).D (y b).covers (y b).main (i b) (A b))) := by
  have f := h.data.scalarBasis (fun b => (y b).D)
  have w := layers h
  have act := Spectral.Table.product f w.fourthLength (fun b => (y b).N.fourthRows_spec)
    (fun b => (y b).D.activeRows) (fun b => activeMatrix (y b) (A b)) w.activeLength t
  apply Word.congr (Spectral.Table.mul f w.fourthLength
    (fun b => (y b).N.fourthRows_spec) act (spectralProduct h i hi))
  intro b
  exact congrArg (Spectral.encode (y b).D.scalarBasis (y b).N.fourthRows)
    (Physical.projector_matrix (y b).D (y b).covers (y b).main (i b) (A b)).symm

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
