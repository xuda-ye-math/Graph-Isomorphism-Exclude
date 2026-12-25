module

public import Isomorphism.LogSquared.CoordinateRAM.RowTape
public import Isomorphism.LogSquared.CoordinateRAM.RowItem

@[expose] public section

/-! # One restricted answer gives the corresponding translated coset -/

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

open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart
open GI.Vector.Affine.Frame.Coordinate
open GI.FiniteAlgebra.Dispatch

def localBits (y : ChiefJob) (i : Index y) (q : y.N.VectorPair) :=
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  Tape.singleBits y.D y.covers y.main (atRow y i) (slots y) (dimension y)
    scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y))
    (rowAct y i) q

def cutRows (y : ChiefJob) (i : Index y) := (rowGens y i).map (rowAct y i)

theorem rowShift_eq (y : ChiefJob) (i : Index y) (q : y.N.VectorPair)
    (g : stabilizerAt y i) :
    Adjusted.shift false y.s ((Codec.permutation y.s).put (rowAct y i g))
      (localBits y i (Chart.back q g.val)) = Solvable.reply (rowAct y i) (rowPiece y i q g) := by
  let _ := Fintype.ofFinite (Native.Whole y.D y.covers y.main (orbits y.D))
  exact Tape.piece_bits y.D y.covers y.main (atRow y i) (slots y) (dimension y)
    scalarCoefficient tracePower
    (PreSource.suppliedRequests y.D y.covers y.main y.polar (dimension y) (slots y))
    (rowAct y i) q g

def ReadsBranch : Prop :=
  ∀ {α : Type} {Γ : Formula.Context α} (y : α → ChiefJob), ChartData Γ y → Columns Γ y →
    ∀ i : ∀ b, Index (y b), Num Γ (fun b => (i b).val) →
    PermList Γ (fun b => cutRows (y b) (i b)) →
    ∀ q : ∀ b, (y b).N.VectorPair,
      Word Γ (fun b => (y b).row (q b).source) →
      Word Γ (fun b => (y b).row (q b).target) →
      Word Γ (fun b => localBits (y b) (i b) (q b))

variable {y : α → ChiefJob}
    (h : ChartData Γ y) (l : Columns Γ y)
    (i : ∀ b, Index (y b)) (hi : Num Γ (fun b => (i b).val))
    (q : ∀ b, (y b).N.VectorPair)
    (hl : Word Γ (fun b => (y b).row (q b).source))
    (hr : Word Γ (fun b => (y b).row (q b).target))
    (hs : PermList Γ (fun b => cutRows (y b) (i b)))

include h l hi hl hr hs

theorem rowShift (read : ReadsBranch)
    (g : ∀ b, stabilizerAt (y b) (i b))
    (hg : Scan.Table Γ (fun b => rowAct (y b) (i b) (g b))) :
    Word Γ (fun b => Solvable.reply (rowAct (y b) (i b))
      (rowPiece (y b) (i b) (q b) (g b))) := by
  let t := fun b => Chart.back (q b) (g b).val
  have ht := backwards h q hr (fun b => (g b).val) hg
  have hw := read y h l i hi hs t hl ht
  exact (Adjusted.shift_word false h.data.degree hg hw).congr fun b =>
    rowShift_eq (y b) (i b) (q b) (g b)

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
