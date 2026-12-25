module

public import Isomorphism.LogSquared.FrameRAM.BandOutput
public import Isomorphism.LogSquared.FrameRAM.GradeBandVisible

@[expose] public section

/-! # Compute both subspaces for a common-band comparison from the coset representative -/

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

open Blocks Blocks.Sections
variable {j : ∀ i, (u i).Ticket (D i) (w i) (t i)}
    (h : Problem Γ w x t s) (view : Projected Γ D w x t u) (board : Board Γ b l ys)
    (hj : Num Γ (fun i => (j i).depth))

include hj in
theorem Problem.bandSource (d : Read Γ b) :
    Word Γ (fun i => (bandData (s i) (h.exact i) (j i)).sourceWord) :=
  (h.bandDataVisible (j := j) d hj).source (h.point (j := j) d hj)

include view board hj in
theorem Problem.bandTarget
    (hr : Scan.Table Γ (fun i => (u i).act (j i).coset.rep)) :
    Word Γ (fun i => (bandData (s i) (h.exact i) (j i)).targetWord) :=
  (h.bandDataVisible (j := j) board.toRead hj).target
    (h.shifted (j := j) view board.entry board.points board.mask hj hr)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
