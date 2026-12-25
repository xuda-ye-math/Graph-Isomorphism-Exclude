module

public import Isomorphism.LogSquared.FrameRAM.PlaneExtension
public import Isomorphism.LogSquared.FrameRAM.PlaneGenerate

@[expose] public section

/-! # The extended subspace from the original generator rows -/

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
namespace Extension
open scoped TensorProduct
variable {p : ℕ} [Fact p.Prime] {d : Plane p} (e : d.Extension)

theorem spanning (u : d.Flat) : rowSpan d.F u.rows = u.U := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro x hx
    exact u.spans.le (row_mem hx)
  intro x hx
  exact Submodule.span_le_restrictScalars (ZMod p) d.F {v | v ∈ u.rows} (u.spans.ge hx)

theorem rows (u : d.Flat) : rowSpan e.E (u.rows.map e.send) = u.U.baseChange e.E := by
  rw [← spanning u,rowSpan,rowSpan,Submodule.baseChange_span]
  apply congrArg (Submodule.span e.E)
  ext y
  exact List.mem_map

def flat (u : d.Flat) : e.space.Flat :=
  e.space.generate (u.U.baseChange e.E) (u.rows.map e.send) (e.rows u)

end Extension
end Plane

end Node

end GI.LogSquared.FrameRAM
end
