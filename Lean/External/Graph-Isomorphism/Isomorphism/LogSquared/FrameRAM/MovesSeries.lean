module

public import Isomorphism.LogSquared.FrameRAM.MovesLeast
public import Isomorphism.LogSquared.FrameRAM.MovesChain

@[expose] public section

/-! # Uniform matrix access to every composition factor -/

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

theorem length_bound (k : ℕ) : (a.series k).rows.length ≤ a.n := by
  cases k with
  | zero => exact Nat.zero_le _
  | succ j => exact Space.packed _

variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {a : ∀ i, Moves (p i)}
variable (h : Read Γ a)
include h

theorem Read.series {k : α → ℕ} (hk : Num Γ k) :
    Display Γ (a := a) (fun i => (a i).series (k i)) :=
  h.repeat (fun i => (a i).series) h.zero (fun i => (a i).length_bound)
    (fun _ _ s => (s.lift s.up.least).pack) hk
end Moves

end Node

end GI.LogSquared.FrameRAM
end
