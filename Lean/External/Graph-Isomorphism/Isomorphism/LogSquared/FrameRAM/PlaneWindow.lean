module

public import Isomorphism.LogSquared.FrameRAM.PlaneProjectionRead

@[expose] public section

/-! # Explicit generators of the maps respecting two subspaces -/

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
open GI.Auxiliary.SingleExponential.Linearization GI.Auxiliary.Common
open GI.FiniteAlgebra.Dispatch
open Summand.Assembly.Primary
variable {p : ℕ} [Fact p.Prime] {d : Plane p} (x u : d.Flat)

def Flat.candidates :=
  Fiber.rows (BasisRAM.axes d.opRows) (BasisRAM.axes d.raw)
    ((constraint (BasisRAM.axes d.c) x.rows u.rows).comp d.includeMap) []

theorem Flat.candidates_span : rowSpan (ZMod p) (x.candidates u) =
    (window x.U u.U).restrictScalars (ZMod p) := by
  rw [candidates,Fiber.span,show rowSpan (ZMod p) ([] : List (End (ZMod p) d.V)) = ⊥
    by simp [rowSpan]]
  ext T
  change constraint (BasisRAM.axes d.c) x.rows u.rows (d.includeMap T) = 0 ↔ _
  rw [constraint_ker,x.spans,u.spans]
  rfl
end Plane

end Node

end GI.LogSquared.FrameRAM
end
