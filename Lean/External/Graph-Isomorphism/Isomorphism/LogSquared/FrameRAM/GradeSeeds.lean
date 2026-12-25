module

public import Isomorphism.LogSquared.FrameRAM.GradeFirst
public import Isomorphism.LogSquared.FrameRAM.LockReduce

@[expose] public section

/-! # Obtain the loop count and the initial short generating list -/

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

include h board in
theorem Problem.gradeLimit :
    Num Γ (fun i => ((numbering (p i) (x i)).pass (D i) (w i) (t i)).limit) := by
  apply (h.opposite board.toRead).size.congr
  intro i
  change _ = finrank (b i).node.Z (corner (x i))ᵐᵒᵖ
  rw [finrank_eq_card_basis (opBasis (x i) (s i) (h.exact i)),Fintype.card_fin]

include view in
theorem Projected.gradeSeeds :
    PermList Γ (fun i => (((numbering (p i) (x i)).pass (D i) (w i) (t i)).seeds.entries.map
      (numbering (p i) (x i)).act)) := by
  have z : PermList Γ (fun i => (initial (D i) (w i) (x i)).map
      (numbering (p i) (x i)).act) := by
    exact Word.congr view.rows fun i => congrArg (Codec.permutation _).list.put
      ((numbering (p i) (x i)).generatorRows (D i) (w i)).symm
  exact Word.congr (z.compressed view.width) fun i => congrArg (Codec.permutation _).list.put
    ((numbering (p i) (x i)).seedOrder (D i) (w i) (t i))

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
