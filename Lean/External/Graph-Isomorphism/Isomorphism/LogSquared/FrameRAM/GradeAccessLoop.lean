module

public import Isomorphism.LogSquared.FrameRAM.GradeOne
public import Isomorphism.LogSquared.FrameRAM.RadicalFinish
public import Isomorphism.LogSquared.FrameRAM.AnchorPull

@[expose] public section

/-! # Obtain a transition uniformly at any valid stage of the projected problem -/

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

variable (h : Problem Γ w x t s)
    (view : Projected Γ D w x t (fun i => numbering (p i) (x i)))
    (board : Board Γ b l ys)

attribute [local instance] finiteImage

variable (ctx : Anchor.ContextReady Γ x p) (down : Anchor.Down Γ x p)
    (hrg : PermList Γ (fun i => (residualGens (x i)).map (numbering (p i) (x i)).act))
    (hb : Num Γ (fun i => (b i).costCap))

include h view board ctx down hrg hb

set_option maxHeartbeats 500000 in
theorem Problem.loopAccess :
    RadicalPass.Access Γ (fun i => (numbering (p i) (x i)).pass (D i) (w i) (t i))
      (fun i => (b i).period) := by
  intro β Δ e inc j hj hc ht
  exact (h.pull inc).oneGrade (p := fun i => p (e i)) (j := j)
    (view.pull inc) (board.pull inc) hc (Word.weaken hrg inc) (hb.weaken inc) hj ht
    (ctx.pull inc) (down.pull inc)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
