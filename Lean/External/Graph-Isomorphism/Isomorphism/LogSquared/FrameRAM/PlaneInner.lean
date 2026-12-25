module

public import Isomorphism.LogSquared.FrameRAM.PlaneFlat
public import Isomorphism.SingleExponential.Auxiliary.Basis.Fiber

@[expose] public section

/-! # Readable nested subspaces over the same field -/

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
open GI.Auxiliary.Common
namespace Flat
variable {p : ℕ} [Fact p.Prime] {d : Plane p} (u v : d.Flat)

def restrict : u.inside.Flat where
  U := v.U.submoduleOf u.U
  rows := Fiber.rows (axes u.inside.c) (axes d.c) u.embed v.rows
  spans := by rw [Fiber.span,v.spans]; rfl

def meet : d.Flat where
  U := v.U ⊓ u.U
  rows := Fiber.slice (axes d.c) LinearMap.id u.rows v.rows
  spans := by
    rw [Fiber.slice_span,v.spans,u.spans]
    rfl

end Flat
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable {u v : ∀ i, (d i).Flat} (h : Display Γ u)
include h

theorem Display.inside : Read Γ (fun i => (u i).inside) := by
  refine ⟨h.embed.source,h.scalars.field,h.embed.source.width,?_⟩
  intro β Δ e inc c x hc hx
  have f := (h.pull inc).embed
  exact f.back (fun i => (u (e i)).injective) (fun i => c i • x i)
    (h.scalars.act inc c (fun i => (u (e i)).embed (x i)) hc (f.apply x hx))

theorem Display.restrict (k : Display Γ v) :
    Display Γ (d := fun i => (u i).inside) (fun i => (u i).restrict (v i)) :=
  ⟨h.inside,h.embed.fiber _ k.rows⟩

theorem Display.meet (k : Display Γ v) :
    Display Γ (d := d) (fun i => (u i).meet (v i)) :=
  ⟨h.toRead,(BasisRAM.Map.identity h.base).slice _ h.rows _ k.rows⟩
end Plane

end Node

end GI.LogSquared.FrameRAM
end
