module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionQuotient
public import Isomorphism.LogSquared.CoordinateRAM.PointActionBlocks

@[expose] public section

/-! # Construct a readable lift from compatible local operators -/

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
    (U : ∀ b x, End (y b).N.powerBase.K
      (slotsAt (y b).D (y b).covers (y b).main (atRow (y b) (i b)) x))

include h hi in
theorem assembledLift (t : ActiveTables Γ (y := y) A)
    (p : ∀ b x, Tape.Compatible (y b).D (y b).covers (y b).main (i b) (A b) (U b) x) :
    Lifted Γ i (fun b => PiTensorProduct.map (U b)) := by
  exact ⟨fun b => Physical.projector (y b).D (y b).covers (y b).main (i b) (A b),
    ambientTable h i hi A t,fun b => Tape.product_descends (y b).D (y b).covers (y b).main
      (i b) (A b) (U b) (p b)⟩

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
