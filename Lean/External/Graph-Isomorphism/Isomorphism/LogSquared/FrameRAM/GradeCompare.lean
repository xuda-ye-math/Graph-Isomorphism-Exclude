module

public import Isomorphism.LogSquared.FrameRAM.FactorObserved
public import Isomorphism.LogSquared.FrameRAM.GradeColumns

@[expose] public section

/-! # An exact comparison test for two readings on a common live block -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
open BasisRAM
attribute [local instance] slotAlg

attribute [local instance] oppositeRing oppositeGroup oppositeAlg opScalars opModule opTower
  coreRing coreGroup

open GI.LogSquared.Positions GI.Service
attribute [local instance] finiteSpace Blocks.Operators.tower
  Blocks.Operators.finiteOp Blocks.Operators.spaceFinite
variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {D : ∀ i, (b i).node.Book (l i)}
    {w : ∀ i, (b i).Hit} {x : ∀ i, (b i).Mark} {t : ∀ i, (b i).group}
    {u : ∀ i, Numbering (x i)} {s : ∀ i, List (b i).group}
    {ys : ∀ i, List (b i).node.Y}

attribute [local instance] finiteCorner residue_normal Splitting.Reduction.finiteResidue
open GI.LogSquared.FrameRAM.Splitting Splitting.Reduction Blocks.Motion Blocks.Sections

attribute [local instance] semiCorner
variable {j : ∀ i, (u i).Ticket (D i) (w i) (t i)}
    (h : Problem Γ w x t s) (view : Projected Γ D w x t u) (board : Board Γ b l ys)
    (g : ∀ i, Tail.group (j i).coset) (hg : Scan.Table Γ (fun i => (u i).act (g i).val))
    (r : ∀ i, factorIndex (s i) (h.exact i)) (hr : Num Γ (fun i => (r i).val))
include view board hg hr

variable (g' : ∀ i, Tail.group (j i).coset) (hg' : Scan.Table Γ (fun i => (u i).act (g' i).val))
    (k : ∀ i, factorIndex (s i) (h.exact i))
    (hit : ∀ i, stepFactor (s i) (h.exact i) (j i) (g i) (r i) = k i)
    (hit' : ∀ i, stepFactor (s i) (h.exact i) (j i) (g' i) (r i) = k i)
include hg' hit hit'

theorem Problem.sameReading : Num Γ (fun i =>
    bit (equalAt (opBasis (x i) (s i) (h.exact i)) (Numbering.tailLaw (j i))
      (r i) (k i) (g i) (g' i))) :=
  Reduction.equalAtBit (h.opposite board.toRead) (j := r) hr
    (fun i => Numbering.tailLaw (j i)) g (h.twist view board (fun i => (g i).val) hg)
    (h.columnTwist (j := j) view board g hg) (k := k)
    hit
    g' (h.twist view board (fun i => (g' i).val) hg')
    (h.columnTwist (j := j) view board g' hg')
    hit'

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
