module

public import Isomorphism.LogSquared.FrameRAM.ReadingScan
public import Isomorphism.LogSquared.FrameRAM.GradeHit
public import Isomorphism.LogSquared.FrameRAM.GradeComparable

@[expose] public section

/-! # Read the sublist of transporters between two specified factors -/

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


include hk in
theorem Problem.reaches (j : ∀ i, (u i).Ticket (D i) (w i) (t i)) :
    Readings.Hits (Γ := Γ)
      (f := fun i => (reading (opBasis (x i) (s i) (h.exact i))
        (Numbering.tailLaw (j i)) (r i) (k i)))
      (v := fun i (g : Tail.group (j i).coset) => (u i).act g.val) := by
  intro β Δ e inc z hz
  exact (h.pull inc).readingHit (j := fun i => j (e i)) (view.pull inc) (board.pull inc)
    z hz (fun i => r (e i)) (hr.weaken inc) (fun i => k (e i)) (hk.weaken inc)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
