module

public import Isomorphism.LogSquared.FrameRAM.MovesRepeat
public import Isomorphism.LogSquared.FrameRAM.MovesSmall

@[expose] public section

/-! # Render all strict cuts in a single bounded loop -/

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

theorem bound_descend (k : ℕ) : (a.descend k).rows.length ≤ a.n := by
  induction k with
  | zero =>
    change (BasisRAM.axes a.b).gens.length ≤ a.n
    simp [BasisRAM.axes,Coordinates.fromBasis]
  | succ j ih =>
    rw [descend,Space.shrink]
    split
    · exact ih
    exact Space.packed _

variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}
variable (h : Read Γ a)
include h

theorem Read.least : Display Γ (a := a) (fun i => (a i).least) :=
  h.repeat (fun i => (a i).descend) h.whole (fun i => (a i).bound_descend)
    (fun _ _ s => s.shrink) h.base.size
end Moves

end Node

end GI.LogSquared.FrameRAM
end
