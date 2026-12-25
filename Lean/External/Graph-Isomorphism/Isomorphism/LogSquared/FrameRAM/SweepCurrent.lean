module

public import Isomorphism.LogSquared.FrameRAM.SweepContextPull
public import Isomorphism.LogSquared.FrameRAM.SweepFilter
public import Isomorphism.LogSquared.FrameRAM.SweepChoices

@[expose] public section

/-! # Filter in a running subgroup without changing the ordered positions -/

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

theorem Entry.currentBatch {k : α → ℕ} (span : SpanRead Γ a l k) (j : ∀ i, Fin (words (l i).length (k i)).length)
    (hj : Num Γ (fun i => (j i).val)) (c : ∀ i, GeneratorCoset (a i).H)
    (hc : Word Γ (fun i => (a i).output (some (c i)))) :
    ∃ r : ∀ i, ((a i).current (c i)).FilterRun ((a i).batch (l i) (k i) (j i)),
      Word Γ (fun i => ((a i).current (c i)).output (r i).result.answer) := by
  obtain ⟨s,w⟩ := Solvable.parts (fun i => (a i).act) (fun i => some (c i)) h.degree hc
  have z := h.onCurrent c w s
  have live : SpanRead Γ (fun i => (a i).current (c i)) l k :=
    ⟨span.width,span.rows,span.room⟩
  exact z.filterBatch main (points.onCurrent c) (context.current c) coeff scale large
    (Below.current down c) live j hj

end Node

end GI.LogSquared.FrameRAM
end
