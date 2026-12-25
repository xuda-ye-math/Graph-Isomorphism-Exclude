module

public import Isomorphism.LogSquared.FrameRAM.GradeFilter

@[expose] public section

/-! # Recover all ordered center transporters from a displayed transversal -/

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
variable (k : ∀ i, factorIndex (s i) (h.exact i)) (hk : Num Γ (fun i => (k i).val))
include view board hr

variable (xs : ∀ i, List (Tail.group (j i).coset))
    (hx : PermList Γ (fun i => (xs i).map (fun g => (u i).act g.val)))
include hk hx

set_option maxHeartbeats 550000 in
theorem Problem.selected :
    PermList Γ (fun i => (@Readings.selected _ _ (Classical.typeDecidableEq _) (reading (opBasis (x i) (s i) (h.exact i))
        (Numbering.tailLaw (j i)) (r i) (k i)) (xs i)).map
      (fun g => (u i).act g.val)) :=
  @Readings.scan _ Γ _ _ (fun _ => Classical.typeDecidableEq _) _ (fun i => (reading (opBasis (x i) (s i) (h.exact i))
        (Numbering.tailLaw (j i)) (r i) (k i))) xs
    (fun i (g : Tail.group (j i).coset) => (u i).act g.val) view.width hx
    (h.reaches view board r hr k hk j) (h.comparable view board r hr k j)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
