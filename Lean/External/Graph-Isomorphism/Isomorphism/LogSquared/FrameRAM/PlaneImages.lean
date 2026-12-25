module

public import Isomorphism.LogSquared.FrameRAM.PlaneQuotient

@[expose] public section

/-! # Computable scalar action and lists of generators on quotient planes -/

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
variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}
variable {u v : ∀ i, (d i).Flat} (h : Display Γ u)
include h

theorem Display.up : Read Γ (fun i => (u i).up) := by
  refine ⟨h.projection.target,h.scalars.field,h.projection.target.width,?_⟩
  intro β Δ e inc c x hc hx
  let a := fun i => (u (e i)).rep (x i)
  have k := h.pull inc
  have t := k.projection.apply (fun i => (show (d (e i)).F from c i) • a i)
    (h.scalars.act inc c a hc (k.represent.apply x hx))
  apply t.congr
  intro i
  apply congrArg ((u (e i)).up.put)
  exact congrArg (fun z : (u (e i)).up.V => c i • z) ((u (e i)).sectionRight _)

theorem Display.image (k : Display Γ v) :
    Display Γ (d := fun i => (u i).up) (fun i => (u i).image (v i)) :=
  ⟨h.up,h.projection.pushRows _ k.rows⟩
end Plane

end Node

end GI.LogSquared.FrameRAM
end
