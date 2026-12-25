module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionDecode

@[expose] public section

/-! # Identify the original tensor operator and the native vector encoding at the scheduled job -/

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

variable (y : ChiefJob) (r : Index y) (q : LinePair y r)


abbrev restrictedRow {p n k : ℕ} [Fact p.Prime] {K V : Type} [Field K]
    [Algebra (ZMod p) K] [AddCommGroup V] [Module K V]
    (b : Module.Basis (Fin k) (ZMod p) K) (c : Module.Basis (Fin n) K V) (v : V) :=
  let _ : Module (ZMod p) V := Module.compHom _ (algebraMap (ZMod p) K)
  let _ : IsScalarTower (ZMod p) K V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  Elimination.row (Coordinates.fromBasis (tower b c)).tests v

abbrev restrictedSample (v : rowSpace y r) :=
  restrictedRow y.D.scalarBasis (SampleChart.nativeBasis y r) v

theorem sample_eq (v : rowSpace y r) :
    SampleChart.encode y r v = restrictedSample y r v :=
  StackRead.restrictCode y.D.scalarBasis (SampleChart.nativeBasis y r) v

abbrev tensors :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  tensorAt y.D y.covers y.main (atRow y r)
    (scanned y.D y.covers y.main (atRow y r) (PreSource.ready y.D y.covers y.main (slots y) (atRow y r)))

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
