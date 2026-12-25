module

public import Isomorphism.LogSquared.FrameRAM.GradeAxis

@[expose] public section

/-! # Read the basis, band and source generator for the requested layer -/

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
    (h : Problem Γ w x t s) (d : Read Γ b) (hj : Num Γ (fun i => (j i).depth))
include d hj

theorem Problem.input :
    @Shown α (fun i => (b i).node.p) (fun i => (layerAxis (s i) (h.exact i) (j i)).1)
      (fun _ => inferInstance) (fun i => (j i).input.W) (fun i => (j i).input.add)
      (fun i => (j i).input.base) Γ (fun i => (layerAxis (s i) (h.exact i) (j i)).2) :=
  Powers.Window.inputShown (w := fun i => window (x i) (s i) (h.exact i) 0)
    (U := fun i => (u i).stageCover (D i) (w i))
    (y := fun i => (w i).destination (t i))
    (fun i => Numbering.live (s i) (h.exact i) (j i)) (h.access d hj)

theorem Problem.band :
    Word Γ (fun i => matrix (layerAxis (s i) (h.exact i) (j i)).2
      (layerBand (s i) (h.exact i) (j i))) :=
  Powers.Window.bandInside (w := fun i => window (x i) (s i) (h.exact i) 0)
    (U := fun i => (u i).stageCover (D i) (w i))
    (y := fun i => (w i).destination (t i))
    (fun i => Numbering.live (s i) (h.exact i) (j i)) (h.access d hj)

theorem Problem.point :
    Word Γ (fun i => vector (layerAxis (s i) (h.exact i) (j i)).2 (j i).input.point) :=
  Powers.Window.point (w := fun i => window (x i) (s i) (h.exact i) 0)
    (U := fun i => (u i).stageCover (D i) (w i))
    (y := fun i => (w i).destination (t i))
    (fun i => Numbering.live (s i) (h.exact i) (j i)) (h.access d hj)
    (d.contract (fun i => (b i).origin) d.data.left)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
