module

public import Isomorphism.LogSquared.FrameRAM.LockSection
public import Isomorphism.LogSquared.FrameRAM.GradeRepresentatives

@[expose] public section

/-! # Compute the stabilizing subsequence for a specified central factor -/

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


abbrev readingsAt {b : Sheet} {l : List b.node.v.P.I} {D : b.node.Book l}
    {w : b.Hit} {x : b.Mark} {t : b.group} {u : Numbering x}
    (s : List b.group) (hs : listGroup s = locker x) (j : u.Ticket D w t)
    (r : factorIndex s hs) :=
  reading (opBasis x s hs) (Numbering.tailLaw j) r r

def identityArrows {b : Sheet} {l : List b.node.v.P.I} {D : b.node.Book l}
    {w : b.Hit} {x : b.Mark} {t : b.group} {u : Numbering x}
    (s : List b.group) (hs : listGroup s = locker x) (j : u.Ticket D w t)
    (r : factorIndex s hs) :=
  let f := readingsAt s hs j r
  (u.representatives j.coset).filter (fun g => decide (f g = f 1))

include view board hr hc hrg hb in
set_option maxHeartbeats 600000 in
theorem Problem.identityArrows :
    PermList Γ (fun i => (Sheet.identityArrows (s i) (h.exact i) (j i) (r i)).map
      (fun g => (u i).act g.val)) := by
  refine Readings.matching (fun i => readingsAt (s i) (h.exact i) (j i) (r i))
    (fun i => (u i).representatives (j i).coset)
    (fun i (g : Tail.group (j i).coset) => (u i).act g.val) view.width
    (Numbering.readReps u (fun i => (j i).coset) view.width hc hrg hb)
    (h.reaches view board r hr r hr j) (h.comparable view board r hr r j)
    (fun _ => 1) ((Scan.Table.identity view.width).congr fun i => by simp) ?_
  intro i
  exact (reading_iff _ _).mpr ((factorMotion (s i) (h.exact i) (j i)).action.act_one (r i))

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
