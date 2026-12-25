module

public import Isomorphism.LogSquared.FrameRAM.StackReady

@[expose] public section

/-! # Use exactly the remaining panel and the current ticket generators for the stack host -/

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

open Blocks Blocks.Sections
variable {j : ∀ i, (u i).Ticket (D i) (w i) (t i)}
    (h : Problem Γ w x t s) (view : Projected Γ D w x t u) (board : Board Γ b l ys)
    (hj : Num Γ (fun i => (j i).depth))


def Numbering.host {b : Sheet} {x : b.Mark} (u : Numbering x) (z : GeneratorCoset (image x)) :
    Stacks.Host (Tail.group z) where
  Y := b.node.Y
  z := b.node.z
  panel := b.node.v.P.without b.B
  incl := (image x).subtype.comp (Tail.group z).subtype
  injective := (image x).subtype_injective.comp (Tail.group z).subtype_injective
  degree := u.degree
  act := u.act.comp (Tail.group z).subtype
  faithful := u.faithful.comp (Tail.group z).subtype_injective

include view board hj in
theorem Problem.bandAccess (hr : Scan.Table Γ (fun i => (u i).act (j i).coset.rep)) :
    Bands.Access Γ (fun i => bandData (s i) (h.exact i) (j i))
      (fun i => (u i).host (j i).coset) := by
  refine ⟨h.bandDataVisible (j := j) board.toRead hj,h.opposite board.toRead,view.width,
    h.bandSource (j := j) hj board.toRead,h.bandTarget (j := j) view board hj hr,?_,?_⟩
  · intro β Δ e inc g hg
    exact (h.pull inc).bandMove (j := fun i => j (e i)) (view.pull inc) (board.pull inc)
      (hj.weaken inc) g hg
  · intro β Δ e inc g hg
    exact (h.pull inc).twist (view.pull inc) (board.pull inc) (fun i => (g i).val) hg

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
