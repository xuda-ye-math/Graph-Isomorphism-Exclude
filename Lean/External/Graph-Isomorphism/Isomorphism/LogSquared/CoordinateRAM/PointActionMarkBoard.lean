module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkNative
public import Isomorphism.LogSquared.CoordinateRAM.PointActionMarkEntry
public import Isomorphism.LogSquared.CoordinateRAM.PointActionOperator

@[expose] public section

/-! # Read the full coefficient in the selected presentation -/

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

theorem branchRank {b : α → Branch} (g : ∀ i, (b i).board.A.ambient)
    (hg : AmbientView Γ (fun i => (b i).board) g) :
    ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ s : ∀ i, (b (e i)).z.Row,
    Num Δ (fun i => ((b (e i)).board.numberAt (s i)).val) →
    Num Δ (fun i => ((b (e i)).board.numberAt
      (((b (e i)).asActor (g (e i))).val.outer (s i))).val) := by
  intro β Δ e inc s hs
  exact (hg inc).forward s hs

theorem onBranch {y : α → ChiefJob} (i : ∀ b, Index (y b))
    (g : ∀ b, Tape.Element (branch (y b) (i b)).board)
    (hg : AmbientView Γ (fun b => (branch (y b) (i b)).board) g) :
    ReadsMarks Γ y i (fun b => (branch (y b) (i b)).asActor (g b)) :=
  branchRank (b := fun b => branch (y b) (i b)) g hg

open SampleChart GI.RAM.Quartic.Elimination

abbrev selectedValue (y : ChiefJob) (i : Index y)
    (g : Tape.Element (branch y i).board) (j : (frame y i).R.Big)
    (r s : Fin (localColumns y i j.val).size) :=
  (markBasis y i j).repr
    (internalMove y i j ((branch y i).asActor g) (markBasis y i j s)) r

theorem selectedCoefficient {y : α → ChiefJob} (h : ChartData Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (g : ∀ b, Tape.Element (branch (y b) (i b)).board)
    (hg : AmbientView Γ (fun b => (branch (y b) (i b)).board) g)
    (j : ∀ b, (frame (y b) (i b)).R.Big)
    (hj : Spectral.At Γ (fun b => (y b).D.activeRows) (fun b => (j b).val))
    (r s : ∀ b, Fin (localColumns (y b) (i b) (j b).val).size)
    (hr : Num Γ (fun b => (r b).val)) (hs : Num Γ (fun b => (s b).val)) :
    Word Γ (fun b => row (Coordinates.fromBasis (y b).D.scalarBasis).tests
      (selectedValue (y b) (i b) (g b) (j b) (r b) (s b))) := by
  with_reducible_and_instances
    exact quotientMark h i j hj (fun b => (branch (y b) (i b)).asActor (g b))
      hi (onBranch i g hg) r s hr hs

end JobTape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
