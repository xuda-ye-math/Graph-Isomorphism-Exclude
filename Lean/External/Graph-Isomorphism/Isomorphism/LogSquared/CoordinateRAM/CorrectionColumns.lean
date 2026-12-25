module

public import GIReduce.LogSquared.Coordinates.JoinedColumns
public import Isomorphism.LogSquared.CoordinateRAM.CorrectionLink
public import Isomorphism.LogSquared.CoordinateRAM.CorrectionDirect
public import Isomorphism.Enumeration.Chief.Columns.Reader

@[expose] public section

/-! # Read the quotient samples from a projector in the original column order -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic
open GI.LogSquared.Wide.Wire.RecoveryPlay
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.Position.Batches GI.Vector.Source
attribute [local instance] GI.Vector.Affine.Frame.FourthPower.spaceGroup
  GI.Vector.Affine.Frame.FourthPower.spaceModule


open GI.RAM.First.Quartic.Inflation.Affine GI.Vector.Coordinates.Decompose.Effective
open scoped _root_.Classical

abbrev rowSpace (y : ChiefJob) (i : Index y) :=
  (family y).W (atRow y i)

abbrev rowProjection (y : ChiefJob) (i : Index y) :=
  joinedColumns y.D y.covers y.main (atRow y i)

abbrev splitTests (y : ChiefJob) (i : Index y) (s : (rowProjection y i).Split) :=
  GI.RAM.Quartic.Columns.restrict y.D.scalarBasis s.columns.coords

variable {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (s : ∀ b, (rowProjection (y b) (i b)).Split)

def Projected (Γ : Formula.Context α) {y : α → ChiefJob} (i : ∀ b, Index (y b))
    (s : ∀ b, (rowProjection (y b) (i b)).Split) : Prop :=
  Spectral.Table Γ (fun b => (y b).D.scalarBasis) (fun b => (y b).N.fourthRows)
    (fun b => LinearMap.toMatrixAlgEquiv (y b).N.ambientFourthBasis (s b).columns.block)

variable (t : Projected Γ i s)
include h t

theorem splitChart :
    ScalarChart Γ (fun b => (y b).D.scalarBasis)
      (fun b => splitTests (y b) (i b) (s b))
      (fun b => (rowProjection (y b) (i b)).quotientBasis) :=
  GI.RAM.Quartic.Columns.quotient (C := fun b => (s b).columns)
    (h.data.scalarBasis (fun b => (y b).D)) (layers h).fourthLength t

theorem splitPower (v : ∀ b, (y b).N.V) (hv : Word Γ (fun b => (y b).row (v b))) :
    Word Γ (fun b => Elimination.row (splitTests (y b) (i b) (s b)).tests
      (GenuineRow.sample (family (y b)) (atRow (y b) (i b)) (v b))) := by
  have w := layers h
  have a : GI.RAM.Quartic.Columns.Vector Γ (fun b => (y b).D.scalarBasis)
      (fun b => (y b).N.ambientFourthBasis) (fun b => (y b).N.fourthRows)
      (fun b => (y b).N.power (v b)) := by
    intro β Δ e inc k hk
    exact (w.weaken inc).powerEntry (v := fun z => v (e z)) (hv.weaken inc) (a := k) hk
  apply (GI.RAM.Quartic.Columns.projection (fun b => (s b).columns)
    (h.data.scalarBasis (fun b => (y b).D)) w.fourthLength
    (fun b => (y b).N.fourthRows_spec) t (z := fun b => (y b).N.power (v b)) a).congr
  intro b
  exact congrArg (fun x => Elimination.row (splitTests (y b) (i b) (s b)).tests
    ((family (y b)).q (atRow (y b) (i b)) x)) ((y b).N.fourthExtension_power (v b))

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
