module

public import Isomorphism.LogSquared.FrameRAM.TransversalMass

@[expose] public section

/-! # Bound the unary quotient enumeration by the actual input-dependent label mass -/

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

open Support GI.LogSquared.Positions
variable {l : ∀ i, List (a i).v.P.I} (h : Entry Γ a l)
    {k : α → ℕ} (span : SpanRead Γ a l k) (j : ∀ i, Fin (words (l i).length (k i)).length)
    (hj : Num Γ (fun i => (j i).val)) (large : ∀ i, (a i).z.M < (a i).v.active)

include span hj large in
theorem Entry.enumerationCap (h : Entry Γ a l) :
    Num Γ (fun i => Passive.cap ((a i).batch (l i) (k i) (j i)) (a i).v.P.u) := by
  have d := h.maskSum (fun i => (a i).batch (l i) (k i) (j i)) (h.batchMask span j hj)
  obtain ⟨_,b,c⟩ := span.room
  apply GI.RAM.First.Quartic.Terminal.twoPow ((Num.const Γ 2).mul d) b
  intro i
  have bound := ((a i).batch_bounds (l i) (k i) (j i) (h.distinct i) (h.full i) (large i)).2
  exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 bound)).trans (c i)

end Node

end GI.LogSquared.FrameRAM
end
