module

public import Isomorphism.LogSquared.FrameRAM.GradeAccessLoop
public import Isomorphism.LogSquared.FrameRAM.GradeSeeds
public import Isomorphism.LogSquared.FrameRAM.ImageReturn
public import Isomorphism.LogSquared.FrameRAM.GradeSize
public import Isomorphism.LogSquared.FrameRAM.PairMeasure

@[expose] public section

/-! # Run the full radical filtration and lift its solution to the row stabilizer -/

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

theorem Problem.measured :
    ∃ f : ∀ i, RadicalPass.Route
      ((numbering (p i) (x i)).pass (D i) (w i) (t i)) (b i).period,
      Word Γ (fun i => Solvable.reply (numbering (p i) (x i)).act
        (RadicalPass.Route.last f i).answer) ∧
      ∀ i, let ds := RadicalPass.Route.dims f i
           FrameTree.Levels.squares ds ≤
             5*(b i).node.v.d^2*2^(∑ j ∈ (b i).B, 2*(b i).node.v.P.w j) ∧
           ∀ n ∈ ds, n ≤ (b i).node.v.d := by
  have n := h.gradeLimit (p := p) (D := D) board
  obtain ⟨f,hf⟩ := RadicalPass.finish (b := fun i => (b i).period) (a := fun i =>
    (numbering (p i) (x i)).pass (D i) (w i) (t i)) view.width n view.gradeSeeds
    (h.loopAccess view board ctx down hrg hb)
  exact ⟨f,hf,fun i => RadicalPass.Route.limit f i (b i).primeDimension (b i).price_exp.le⟩

theorem Problem.passResult :
    ∃ f : ∀ i, RadicalPass.Route
        ((numbering (p i) (x i)).pass (D i) (w i) (t i)) (b i).period,
      Word Γ (fun i => Solvable.reply (numbering (p i) (x i)).act
        (PairRun.mk (D := D i) (w := w i) (t := t i)
          (numbering (p i) (x i)) (f i)).finalReply.answer) := by
  obtain ⟨f,hr,_⟩ := h.measured view board ctx down hrg hb
  refine ⟨f,hr.congr ?_⟩
  intro i
  rw [← RadicalPass.Route.last_one f i]

theorem Problem.pairReply :
    ∃ r : ∀ i, PairRun (D i) (w i) (x i) (t i),
      Word Γ (fun i => Solvable.reply (atRow (x i)) (r i).result.answer) := by
  obtain ⟨f,z⟩ := h.passResult view board ctx down hrg hb
  let r := fun i => (⟨numbering (p i) (x i),f i⟩ : PairRun (D i) (w i) (x i) (t i))
  exact ⟨r,view.restore (fun i => (r i).finalReply.answer)
    (fun i => (r i).finalReply.sound.trans
      ((numbering (p i) (x i)).pass_labels (D i) (w i) (t i))) z⟩

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
