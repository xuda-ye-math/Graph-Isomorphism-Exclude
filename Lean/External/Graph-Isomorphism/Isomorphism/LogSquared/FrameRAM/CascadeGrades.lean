module

public import Isomorphism.LogSquared.FrameRAM.CascadeGrade
public import Isomorphism.LogSquared.FrameRAM.CascadePass

@[expose] public section

/-! # A uniform local algorithm for every visible grade -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.RAM.Quartic.Aligned.Common GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
namespace Cascade
attribute [local instance] restrict tower
open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

open Sheet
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
variable {r : α → Root} {f : α → Policy}
variable (h : Problem Γ w x t s)
    (view : Projected Γ D w x t (fun i => numbering (p i) (x i)))
    (board : Board Γ b l ys)

attribute [local instance] finiteImage

variable (ctx : Anchor.ContextReady Γ x p) (bridge : Bridge Γ r b p)
    (hrg : PermList Γ (fun i => (residualGens (x i)).map (numbering (p i) (x i)).act))
    (hb : Num Γ (fun i => (b i).costCap))

include h view board ctx bridge hrg hb

set_option maxHeartbeats 500000 in
theorem grades (f : α → Policy) :
    Grades Γ r b (fun i => (numbering (p i) (x i)).pass (D i) (w i) (t i))
      (fun i => (b i).period) f := by
  intro β Δ e inc j hj hc ht
  exact grade (p := fun i => p (e i)) (j := j) (h.pull inc)
    (view.pull inc) (board.pull inc) hc (Word.weaken hrg inc) (hb.weaken inc) hj ht
    (ctx.pull inc) (bridge.pull inc) (f ∘ e)

set_option maxHeartbeats 540000 in
theorem pair (f : α → Policy) :
    Yield Γ f (Y := fun i => PairRun (D i) (w i) (x i) (t i))
      (fun i z => Solvable.reply (atRow (x i)) z.result.answer)
      (fun i z l => Bill (r i) (b i) l z.dims) := by
  have n := h.gradeLimit (p := p) (D := D) board
  obtain ⟨s,v,y,g⟩ := runPass (k := fun i => (b i).period) (a := fun i =>
    (numbering (p i) (x i)).pass (D i) (w i) (t i)) view.width n view.gradeSeeds
    (grades h view board ctx bridge hrg hb f)
  let z := fun i => (⟨numbering (p i) (x i),v i⟩ : PairRun (D i) (w i) (x i) (t i))
  refine ⟨s,z,?_,?_⟩
  · apply finish y
    intro β Δ e inc u
    apply (view.pull inc).restore (fun i => (z (e i)).finalReply.answer)
      (fun i => (z (e i)).finalReply.sound.trans
        ((numbering (p (e i)) (x (e i))).pass_labels (D (e i)) (w (e i)) (t (e i))))
    apply u.congr
    intro i
    dsimp only [Function.comp_apply]
    rw [← RadicalPass.Route.last_one v (e i)]
    rfl
  intro i
  exact Eq.mpr (congrArg (Bill (r i) (b i) (s i)) (RadicalPass.Route.dims_one v i)) (g i)
end Cascade

end Node

end GI.LogSquared.FrameRAM
end
