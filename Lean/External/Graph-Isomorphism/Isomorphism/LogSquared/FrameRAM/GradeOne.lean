module

public import Isomorphism.LogSquared.FrameRAM.GradeFrame
public import Isomorphism.LogSquared.FrameRAM.AnchorReturn
public import Isomorphism.LogSquared.FrameRAM.GradePass

@[expose] public section

/-! # Produce a certified reply to the actual ticket in the current row -/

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
variable {p : ∀ i, (b i).node.Model}
variable {j : ∀ i, (numbering (p i) (x i)).Ticket (D i) (w i) (t i)}
    (h : Problem Γ w x t s) (view : Projected Γ D w x t (fun i => numbering (p i) (x i))) (board : Board Γ b l ys)
    (hc : PermList Γ (fun i => (j i).coset.generators.map (numbering (p i) (x i)).act))
    (hrg : PermList Γ (fun i => (residualGens (x i)).map (numbering (p i) (x i)).act))
    (hb : Num Γ (fun i => (b i).costCap))
    (hj : Num Γ (fun i => (j i).depth))
    (ht : Scan.Table Γ (fun i => (numbering (p i) (x i)).act (j i).coset.rep))

attribute [local instance] finiteImage

include h view board hc hrg hb hj ht

set_option maxHeartbeats 550000 in
theorem Problem.oneGrade (ctx : Anchor.ContextReady Γ x p) (down : Anchor.Down Γ x p) :
    ∃ r : ∀ i, RadicalPass.Charge (j i).input (b i).period,
      Word Γ (fun i => Solvable.reply
        ((numbering (p i) (x i)).act.comp (Tail.group (j i).coset).subtype) (r i).result.answer) := by
  have a := h.anchorGiven (p := p) (j := j) view board hc hrg hb hj ht
  have f := h.anchorFrame (p := p) (j := j) view board hj ht
  exact Anchor.layerReply (r := fun i => anchor (s i) (h.exact i) (j i) (p i)) ctx a f down

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
