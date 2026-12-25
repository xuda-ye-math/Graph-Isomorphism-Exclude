module

public import Isomorphism.LogSquared.FrameRAM.ShelfTicket
public import Isomorphism.LogSquared.FrameRAM.ShelfPrepare
public import Isomorphism.LogSquared.FrameRAM.TransversalRead
public import Isomorphism.LogSquared.FrameRAM.LockTail

@[expose] public section

/-! # Obtain the full traversal inputs from a projected ticket -/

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
variable (hc : PermList Γ (fun i => (j i).coset.generators.map (u i).act))
    (hrg : PermList Γ (fun i => (residualGens (x i)).map (u i).act))
    (hb : Num Γ (fun i => (b i).costCap))

attribute [local instance] finiteImage
include view board hc hrg hb


variable (hj : Num Γ (fun i => (j i).depth))
    (ht : Scan.Table Γ (fun i => (u i).act (j i).coset.rep))
include hj ht

set_option maxHeartbeats 350000 in
theorem Problem.prepared :
    @Bands.Prepared α (fun i => (b i).node.p) _
      (fun i => (corner (x i))ᵐᵒᵖ) (fun i => Tail.group (j i).coset)
      (fun i => oppositeRing (x i)) _ (fun i => oppositeAlg (x i))
      (fun i => (j i).input) (fun i => finiteCorner (x i))
      (fun i => (residue (x i)).subgroupOf (Tail.group (j i).coset)) _ _ (fun i => (b i).period) Γ
      (fun i => record (s i) (h.exact i) (j i))
      (fun i => (u i).host (j i).coset) := by
  refine ⟨h.scanData (j := j) view board hc hrg hb hj ht,?_,?_⟩
  · have a := Numbering.readSmall u (fun i => (j i).coset) view.width hc hrg hb
    exact Word.congr a fun i => congrArg (Codec.permutation (u i).degree).list.put
      (record_kernel (s i) (h.exact i) (j i)).symm
  · have a := Numbering.readReps u (fun i => (j i).coset) view.width hc hrg hb
    exact Word.congr a fun i => congrArg (Codec.permutation (u i).degree).list.put
      (record_scan (s i) (h.exact i) (j i)).symm

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
