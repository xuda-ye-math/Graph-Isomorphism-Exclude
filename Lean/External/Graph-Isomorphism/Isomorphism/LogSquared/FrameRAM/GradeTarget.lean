module

public import Isomorphism.LogSquared.FrameRAM.GradeTable

@[expose] public section

/-! # Shift the second endpoint by the inverse of the current grade representative -/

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

variable {j : ∀ i, (u i).Ticket (D i) (w i) (t i)}
    (h : Problem Γ w x t s) (view : Projected Γ D w x t u)
    (entry : Entry Γ (fun i => (b i).node) l)
    (points : PointsRead Γ (fun i => (b i).node) ys)
    (mask : Mask Γ (fun i => (b i).node) l (fun i => (b i).B))
    (hj : Num Γ (fun i => (j i).depth))
include view entry points mask hj

theorem Problem.shifted
    (hr : Scan.Table Γ (fun i => (u i).act (j i).coset.rep)) :
    Word Γ (fun i => vector (layerAxis (s i) (h.exact i) (j i)).2 (j i).input.target) := by
  have d := view.toRead
  have inv : Scan.Table Γ (fun i => (u i).act (j i).coset.rep⁻¹) :=
    Word.congr (hr.inv view.width) fun i => by simp only [map_inv]
  have y := d.contract (fun i => (w i).destination (t i))
    (view.toOrdered.destination entry points mask)
  exact Powers.Window.target (w := fun i => window (x i) (s i) (h.exact i) 0)
    (U := fun i => (u i).stageCover (D i) (w i))
    (y := fun i => (w i).destination (t i))
    (fun i => Numbering.live (s i) (h.exact i) (j i)) (h.access d hj)
    (view.act entry points mask (fun i => (j i).coset.rep⁻¹) inv
      (fun i => (w i).destination (t i)) y)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
