module

public import Isomorphism.LogSquared.FrameRAM.GradeTable

@[expose] public section

/-! # Act on an arbitrary aligned vector through the chosen image lift -/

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

theorem Problem.layerMove
    (g : ∀ i, Blocks.Sections.Tail.group (j i).coset)
    (hg : Scan.Table Γ (fun i => (u i).act (g i).val))
    (v : ∀ i, (j i).input.W)
    (hv : Word Γ (fun i => vector (layerAxis (s i) (h.exact i) (j i)).2 (v i))) :
    Word Γ (fun i => vector (layerAxis (s i) (h.exact i) (j i)).2
      ((j i).input.action.act (g i) (v i))) := by
  have d := view.toRead
  have z := Powers.Window.lift (w := fun i => window (x i) (s i) (h.exact i) 0)
    (U := fun i => (u i).stageCover (D i) (w i))
    (y := fun i => (w i).destination (t i))
    (fun i => Numbering.live (s i) (h.exact i) (j i)) (h.access d hj) v hv
  exact Powers.Window.move (w := fun i => window (x i) (s i) (h.exact i) 0)
    (U := fun i => (u i).stageCover (D i) (w i))
    (y := fun i => (w i).destination (t i))
    (fun i => Numbering.live (s i) (h.exact i) (j i)) (h.access d hj) g v
    (view.act entry points mask (fun i => (g i).val) hg _ z)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
