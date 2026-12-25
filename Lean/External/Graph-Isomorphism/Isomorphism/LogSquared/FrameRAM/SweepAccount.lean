module

public import Isomorphism.LogSquared.FrameRAM.SweepReserve
public import Isomorphism.LogSquared.FrameRAM.SweepUniform

@[expose] public section

/-! # Produce the candidate and its one-step reserve from the same filter program -/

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

theorem Entry.measuredSweep :
    ∃ f : ∀ i, (a i).Filters (l i) (4*(a i).z.t),
      Word Γ (fun i => (a i).output (swept (screens (f i)))) ∧
        ∀ i, Filters.Accounted (f i) := by
  obtain ⟨f,hf⟩ := @Entry.filters α Γ a l ys D p R main h points context coeff scale large down _ (h.spans scale)
  refine ⟨f,h.filterSweep points (h.spans scale) f hf,?_⟩
  intro i
  exact Filters.accounted (f i) (h.distinct i) (h.full i) (large i) rfl

end Node

end GI.LogSquared.FrameRAM
end
