module

public import Isomorphism.LogSquared.FrameRAM.MovesField
public import GIMachine.Quartic.Affine.Operators.Structure

@[expose] public section

/-! # Read the operator-field table and the scalar action in the same basis -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
open GI.RAM.First.Quartic.LabelScheme
open scoped _root_.Classical
open GI.LogSquared.Models GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open GI.Service GI.RAM.ShortRead GI.RAM.Auxiliary.SingleExponential
open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
namespace Moves
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}
variable (h : Read Γ a)
include h

theorem Read.field (u : ∀ i, IsField (a i).ring) :
    Plane.Read Γ (fun i => (a i).plane (u i)) := by
  refine ⟨h.base,h.input.opVisible,h.base.width,?_⟩
  intro β Δ e inc c x hc hx
  let z := fun i => a (e i)
  let w : ∀ i, (z i).frame.action.operators := c
  have r := (h.pull inc).input
  exact r.opEval w x (r.fromBasis w hc) hx
end Moves

end Node

end GI.LogSquared.FrameRAM
end
