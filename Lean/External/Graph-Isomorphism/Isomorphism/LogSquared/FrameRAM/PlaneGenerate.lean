module

public import Isomorphism.LogSquared.FrameRAM.PlaneInner

@[expose] public section

/-! # Lists over an extension and their prime-coordinate expansions -/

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
open GI.RAM.Auxiliary.SingleExponential BasisRAM
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Positions GI.LogSquared.Wide.Wire.CoordinatePlay
open GI.RAM.ShortRead
namespace Plane
variable {p : ℕ} [Fact p.Prime] (d : Plane p)

def generate (U : Submodule d.F d.V) (l : List d.V) (h : rowSpan d.F l = U) : d.Flat where
  U := U
  rows := ExtensionRows.expand d.b l
  spans := by rw [ExtensionRows.expand_span,h]

variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}

theorem Read.generate (h : Read Γ d) (U : ∀ i, Submodule (d i).F (d i).V)
    (l : ∀ i, List (d i).V) (s : ∀ i, rowSpan (d i).F (l i) = U i)
    (hl : Word Γ (fun i => (d i).store (l i))) :
    Display Γ (d := d) (fun i => (d i).generate (U i) (l i) (s i)) :=
  ⟨h,h.scalars.expand hl⟩
end Plane

end Node

end GI.LogSquared.FrameRAM
end
