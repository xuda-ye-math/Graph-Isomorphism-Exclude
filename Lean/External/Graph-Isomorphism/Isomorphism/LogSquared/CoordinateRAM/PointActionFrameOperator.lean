module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMatrixToCoeffs
public import Isomorphism.LogSquared.CoordinateRAM.PointSampleMatrix

@[expose] public section

/-! # Read entries of a genuine stabilizer action and of its inverse -/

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



variable (t : ∀ b, stabilizerAt (y b) (i b))
    (ht : Scan.Table Γ (fun b => rowAct (y b) (i b) (t b)))

abbrev genuine (z : ChiefJob) (j : Index z) (u : stabilizerAt z j) :=
  ((family z).fixed (atRow z j)).equiv u

include h hi ht in
theorem measureAction :
    TensorEntry.Coefficients (fun b => nativeBasis (y b) (i b)) Γ
      (fun b => (y b).D.scalarBasis) (fun b => move (y b) (i b) (t b)) := by
  apply TensorEntry.fromTable
  intro β Δ u inc r s hr hs
  have a : Scan.Table Δ (fun b => rowAct (y (u b)) (i (u b)) (t (u b))) := Word.weaken ht inc
  with_reducible_and_instances
    exact entry (h.pull u inc) (fun b => i (u b)) (hi.weaken inc)
      (fun b => t (u b)) a r s hr hs

include h hi ht in
theorem measureInverse :
    TensorEntry.Coefficients (fun b => nativeBasis (y b) (i b)) Γ
      (fun b => (y b).D.scalarBasis) (fun b => move (y b) (i b) (t b)⁻¹) := by
  have k : Scan.Table Γ (fun b => rowAct (y b) (i b) (t b)⁻¹) :=
    Word.congr (ht.inv h.data.degree) fun b => congrArg (Codec.permutation _).put
      (map_inv (rowAct (y b) (i b)) (t b)).symm
  intro β Δ u inc
  exact measureAction h i hi (fun b => (t b)⁻¹) k inc

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
