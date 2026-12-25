module

public import Isomorphism.LogSquared.FrameRAM.SweepContext
public import Isomorphism.LogSquared.FrameRAM.OrderedScreen
public import Isomorphism.LogSquared.FrameRAM.AlignBatch
public import Isomorphism.LogSquared.FrameRAM.TransversalCap

@[expose] public section

/-! # A charged batch uses the actual cuts and only lower-rank cyclic calls -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower coeffAlg coeffTower oppTower
open GI.RAM.Auxiliary.SingleExponential Support
variable {a : α → Node}

variable {l : ∀ i, List (a i).v.P.I} {ys : ∀ i, List (a i).Y}
    {D : ∀ i, (a i).Book (l i)} {p : ∀ i, (a i).Model} {R : ∀ i, Model.Room (p i)}


variable (main : CFSG) (h : Entry Γ a l) (points : PointsRead Γ a ys)
    (context : ContextData Γ a l p R D)
    (coeff : Nonunit.Visible Γ (fun i => (a i).scalarBasis))
    (scale : Scale Γ a) (large : ∀ i, (a i).z.M < (a i).v.active)
    (down : Below Γ a)
include main h points context coeff scale large down

set_option maxHeartbeats 580000 in
theorem Entry.filterBatch {k : α → ℕ} (span : SpanRead Γ a l k) (j : ∀ i, Fin (words (l i).length (k i)).length)
    (hj : Num Γ (fun i => (j i).val)) :
    ∃ r : ∀ i, (a i).FilterRun ((a i).batch (l i) (k i) (j i)),
      Word Γ (fun i => (a i).output (r i).result.answer) := by
  let b := fun i => (a i).sheet (l i) (k i) (j i)
  have d : Sheet.Read Γ b := h.sheetRead span j points large hj coeff
  have m : Mask Γ a l (fun i => (a i).batch (l i) (k i) (j i)) := h.batchMask span j hj
  have f : Sheet.Board Γ b l ys := ⟨d,h,points,m⟩
  have next : Sheet.Earlier Γ b := by
    intro β Δ e inc
    exact down inc
  have big : ∀ i, (b i).Heavy := fun i =>
    ((a i).batch_bounds (l i) (k i) (j i) (h.distinct i) (h.full i) (large i)).1
  have cap : Num Γ (fun i => (b i).costCap) := h.enumerationCap span j hj large
  have hi : ∀ i, (b i).K.index ≤ (b i).costCap := fun i =>
    (a i).cutIndex (l i) (k i) (j i)
  exact @Sheet.Board.solve α Γ b l D p R ys f context cap big next main scale
    (fun i => (b i).costCap) cap hi

end Node

end GI.LogSquared.FrameRAM
end
