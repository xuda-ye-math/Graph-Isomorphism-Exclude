module

public import Isomorphism.LogSquared.FrameRAM.OrderedInduced

@[expose] public section

/-! # Read a corrected lift as a matrix on the retained span -/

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
open GI.Position.Batches.Context.Corrections
variable {b : α → Sheet} {l : ∀ i, List (b i).node.v.P.I} {ys : ∀ i, List (b i).node.Y}

structure Board (Γ : Formula.Context α) (b : α → Sheet) (l : ∀ i, List (b i).node.v.P.I)
    (ys : ∀ i, List (b i).node.Y) : Prop extends Read Γ b where
  entry : Entry Γ (fun i => (b i).node) l
  points : PointsRead Γ (fun i => (b i).node) ys
  mask : Mask Γ (fun i => (b i).node) l (fun i => (b i).B)

namespace Board
variable (h : Board Γ b l ys)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Board Δ (b ∘ e) (fun i => l (e i)) (fun i => ys (e i)) := by
  refine ⟨h.toRead.pull inc,h.entry.pull inc,h.points.pull inc,?_⟩
  intro γ Ω f j
  exact h.mask (e := e ∘ f) ⟨j.port ∘ inc.port,fun k z =>
    (j.value (inc.port k) z).trans (inc.value k (f z))⟩

theorem motion (g : ∀ i, (b i).group) (hg : Scan.Table Γ (fun i => (b i).repr (g i))) :
    Word Γ (fun i => (b i).endRow ((b i).lifts.lift (g i)).val) := by
  apply h.toRead.packAt
  intro β Δ e inc j hj
  have d := h.pull inc
  have u := d.toRead.expand _ (d.toRead.axis j hj)
  exact d.toRead.contract _ (d.toRead.applyLift d.entry d.points d.mask
    (fun i => g (e i)) (Word.weaken hg inc) (fun i => (b (e i)).subBasis (j i)) u)

end Board
end Sheet

end Node

end GI.LogSquared.FrameRAM
end
