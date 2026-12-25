module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionCellFlag

@[expose] public section

/-! # Limit a surviving-block query to two scalar indices in the original quotient -/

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


open GI.Vector.Coordinates.Decompose

abbrev LocalWidth (y : ChiefJob) (i : Index y) (a : y.D.activeSlots) :=
  Tape.activeWidth y.D y.covers y.main (atRow y i) a

abbrev OldMatrix (y : ChiefJob) (i : Index y) (a : y.D.activeSlots)
    (j k : Fin (LocalWidth y i a)) :=
  Units.matrix (Tape.activeBasis y.D y.covers y.main (atRow y i) a) j k

def LiftsUnit (y : ChiefJob) (i : Index y) (a : y.D.activeSlots)
    (j k : Fin (LocalWidth y i a)) (A : Physical.ActiveEnd y.D a) : Prop :=
  let q := Tape.oldProjection y.D y.covers y.main i a
  ∀ v, q (A v) = OldMatrix y i a j k (q v)

def ReadsOldUnits : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    ∀ a : ∀ b, (y b).D.activeSlots, Spectral.At Γ (fun b => (y b).D.activeRows) a →
    (∀ b, ¬IsLine (y b) (a b)) →
    ∀ j k : ∀ b, Fin (LocalWidth (y b) (i b) (a b)),
      Num Γ (fun b => (j b).val) → Num Γ (fun b => (k b).val) →
    ∃ A : ∀ b, Physical.ActiveEnd (y b).D (a b),
      (∀ b, LiftsUnit (y b) (i b) (a b) (j b) (k b) (A b)) ∧
      BlockTable Γ (y := y) a A

include h in
theorem identityTable (a : ∀ b, (y b).D.activeSlots) :
    BlockTable Γ (y := y) a (fun _ => 1) := by
  apply Word.congr (Spectral.Table.constOne (h.data.scalarBasis (fun b => (y b).D))
    (layers h).fourthLength (fun b => (y b).N.fourthRows_spec))
  intro b
  exact congrArg (Spectral.encode (y b).D.scalarBasis (y b).N.fourthRows)
    (Physical.whole_matrix (y b).D (a b)).symm

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
