module

public import Isomorphism.LogSquared.CoordinateRAM.PointTensorBasis

@[expose] public section

/-! # Read the two scalar samples in the exact native tower basis -/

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

abbrev nativeBasis (z : ChiefJob) (j : Index z) := basisAt z.D z.covers z.main (atRow z j)
abbrev towerBasis (z : ChiefJob) (j : Index z) := tower z.D.scalarBasis (nativeBasis z j)

def encode (z : ChiefJob) (j : Index z) (v : rowSpace z j) :=
  Elimination.row (Coordinates.fromBasis (towerBasis z j)).tests v

abbrev value (z : ChiefJob) (j : Index z) (v : z.N.V) :=
  GenuineRow.sample (family z) (atRow z j) v

include h in
theorem measured (s : ∀ b, (rowProjection (y b) (i b)).Split) (t : Projected Γ i s) :
    ScalarChart Γ (fun b => (y b).D.scalarBasis)
      (fun b => splitTests (y b) (i b) (s b))
      (fun b => nativeBasis (y b) (i b)) := by
  have k := splitChart h i s t
  refine ⟨k.space,k.vectors.congr fun b => ?_⟩
  exact congrArg (Elimination.rows (splitTests (y b) (i b) (s b)).tests)
    (basisRows (y b).D (y b).covers (y b).main (atRow (y b) (i b))).symm

include h hi

theorem sample (v : ∀ b, (y b).N.V) (hv : Word Γ (fun b => (y b).row (v b))) :
    Word Γ (fun b => encode (y b) (i b) (value (y b) (i b) (v b))) := by
  obtain ⟨s,t⟩ := readProjectors y h i hi
  exact (measured h i s t).encode (v := fun b => value (y b) (i b) (v b))
    (splitPower h i s t v hv)

theorem dimension : Num Γ (fun b => finrank (y b).N.powerBase.K (rowSpace (y b) (i b))) := by
  obtain ⟨s,t⟩ := readProjectors y h i hi
  exact (measured h i s t).size

end SampleChart

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
