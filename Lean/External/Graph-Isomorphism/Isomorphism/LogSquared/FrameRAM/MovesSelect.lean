module

public import Isomorphism.LogSquared.FrameRAM.Moves

@[expose] public section

/-! # Repeated strict cuts stop on a simple representation -/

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
variable {p : ℕ} [Fact p.Prime] (a : Moves p)

def cut : List a.V :=
  if hn : 0 < a.frame.dimension then
    match a.frame.select hn with
    | .inl c => c.rows
    | .inr _ => []
  else []

abbrev block := rowSpan (ZMod p) a.cut

theorem dichotomy (hn : 0 < a.n) :
    (a.cut = [] ∧ a.action.Simple) ∨
    (a.action.Stable a.block ∧ a.block ≠ ⊥ ∧ a.block ≠ ⊤) := by
  have hm : 0 < a.frame.dimension := a.dimension.symm ▸ hn
  unfold block cut
  rw [dite_eq_left hm]
  cases a.frame.select hm with
  | inl c => exact Or.inr ⟨c.stable,c.nonzero,c.proper⟩
  | inr h => exact Or.inl ⟨rfl,h.down⟩
end Moves

end Node

end GI.LogSquared.FrameRAM
end
