module

public import Isomorphism.LogSquared.FrameRAM.PlaneImages

@[expose] public section

/-! # Move a displayed flat using a field-linear map read in prime coordinates -/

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
variable {p : ℕ} [Fact p.Prime] {d : Plane p} (u : d.Flat)

def Flat.push (T : d.V →ₗ[d.F] d.V) : d.Flat where
  U := u.U.map T
  rows := u.rows.map (T.restrictScalars (ZMod p))
  spans := by
    rw [row_span_map,u.spans]
    rfl

variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable {u v : ∀ i, (d i).Flat} (h : Display Γ u)
include h

theorem Display.push (T : ∀ i, (d i).V →ₗ[(d i).F] (d i).V)
    (ht : BasisRAM.Map Γ (fun i => (d i).c) (fun i => (d i).c)
      (fun i => (T i).restrictScalars (ZMod (p i)))) :
    Display Γ (d := d) (fun i => (u i).push (T i)) :=
  ⟨h.toRead,ht.pushRows _ h.rows⟩
end Plane

end Node

end GI.LogSquared.FrameRAM
end
