module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkRead
public import Isomorphism.LogSquared.CoordinateRAM.PointActionOldBlock

@[expose] public section

/-! # Read the induced action in the measured quotient basis -/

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

open SampleChart GI.RAM.Quartic.Elimination

abbrev markBasis (v : ChiefJob) (k : Index v) (a : (frame v k).R.Big) :=
  (localColumns v k a.val).quotientBasis

set_option maxHeartbeats 1400000 in
include h hj in
theorem quotientMark (hi : Num Γ (fun b => (i b).val)) (hg : ReadsMarks Γ y i g)
    (r s : ∀ b, Fin (localColumns (y b) (i b) (j b).val).size)
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val)) :
    Word Γ (fun b => row (Coordinates.fromBasis (y b).D.scalarBasis).tests
      ((markBasis (y b) (i b) (j b)).repr
        (internalMove (y b) (i b) (j b) (g b)
          (markBasis (y b) (i b) (j b) (s b))) (r b))) := by
  obtain ⟨u,hu,ht⟩ := readRestoredLift h i j hj g hi hg
  let a := fun b => (j b).val
  let C := fun b => localColumns (y b) (i b) (a b)
  have v := h.data.scalarBasis (fun b => (y b).D)
  have n : Num Γ (fun b => (C b).order.length) := oldLength h a hj
  have ord : ∀ b, GI.Vector.Coordinates.Decompose.Effective.Listing (C b).order :=
    fun _ => ⟨List.nodup_finRange _,List.mem_finRange⟩
  have eq : ∀ b x, (C b).q (restoredLift (y b) (i b) (j b) (g b) (u b) x) =
      (internalMove (y b) (i b) (j b) (g b)).toLinearMap ((C b).q x) := by
    intro b x
    exact inducedMove (y b) (i b) (j b) (g b) (u b) (hu b) x
  have c1 : Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (C b).order)
      (fun b => LinearMap.toMatrixAlgEquiv (C b).basis (C b).block) := oldBlock h i hi a hj
  have c2 : Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (C b).order)
      (fun b => LinearMap.toMatrixAlgEquiv (C b).basis
        (restoredLift (y b) (i b) (j b) (g b) (u b))) := ht
  have aux := OldTape.inducedEntry C v n c1 ord
      (fun b => restoredLift (y b) (i b) (j b) (g b) (u b))
      (fun b => (internalMove (y b) (i b) (j b) (g b)).toLinearMap)
      eq c2 r s hr hs
  with_reducible_and_instances exact aux

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
