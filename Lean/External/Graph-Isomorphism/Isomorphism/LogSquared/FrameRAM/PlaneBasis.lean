module

public import Isomorphism.LogSquared.FrameRAM.PlaneImages

@[expose] public section

/-! # Choosing an ordered extension basis and reading its exact dimension -/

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

abbrev basis := ExtensionRows.basis d.F (axes d.c)
abbrev width := (ExtensionRows.select d.F (axes d.c).gens).length

theorem dimension : d.width = d.dim :=
  ((finrank_eq_card_basis d.basis).trans (Fintype.card_fin _)).symm

variable {p : α → ℕ} [∀ i, Fact (p i).Prime] {d : ∀ i, Plane (p i)}

theorem Read.chart (h : Read Γ d) :
    ScalarChart Γ (fun i => (d i).b) (fun i => axes (d i).c) (fun i => (d i).basis) :=
  ⟨h.scalars,h.scalars.basis h.base.basis⟩

theorem Read.dim (h : Read Γ d) : Num Γ (fun i => (d i).dim) :=
  h.chart.size.congr fun i => (d i).dimension

theorem Display.rank {u : ∀ i, (d i).Flat} (h : Display Γ u) :
    Num Γ (fun i => (u i).inside.dim) := h.inside.dim
end Plane

end Node

end GI.LogSquared.FrameRAM
end
