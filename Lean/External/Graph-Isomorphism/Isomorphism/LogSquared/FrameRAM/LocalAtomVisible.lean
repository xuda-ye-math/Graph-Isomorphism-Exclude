module

public import Isomorphism.LogSquared.FrameRAM.LocalAtomBlock

@[expose] public section

/-! # Readable data of the active and fixed summands -/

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
open GI.RAM.ShortRead GI.LogSquared.Positions
namespace Local
open DualAxis
variable {a : α → Space} {U D : ∀ i, (a i).Flat}
  {x y : ∀ i, (a i).V} {ρ : ∀ i, (a i).Motion}
open GI.LogSquared.Wide.Wire GI.Service
variable {g : ∀ i, (a i).G} {S : ∀ i, Subgroup (a i).G} {f : ∀ i, (a i).DualList}
open GI.Linear
namespace Decomposition
structure Visible (Γ : Formula.Context α) (z : α → Decomposition) (W : α → ℕ) : Prop where
  initial : Paired Γ (a := fun i => (z i).space) (fun i => (z i).forms)
  fund : Allowance Γ (fun i => (z i).r) W

variable {z : α → Decomposition} {W : α → ℕ}
namespace Visible
variable (h : Visible Γ z W)
include h


theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Visible Δ (z ∘ e) (W ∘ e) :=
  ⟨h.initial.pull inc,h.fund.pull inc⟩

theorem high : Member Γ (a := fun i => (z i).space) (fun i => (z i).E) :=
  h.initial.high h.fund.radius (fun i => (z i).k)

theorem total : Num Γ (fun i => (z i).sites.rows.length) :=
  (h.initial.positions h.fund.radius (fun i => (z i).k)).length

theorem active : Paired Γ (a := fun i => (z i).active) (fun i => (z i).movingForms) :=
  h.high.active h.initial (fun i => (z i).direct)

theorem quiet : Paired Γ (a := fun i => (z i).quiet) (fun i => (z i).fixedForms) :=
  (h.high.quiet h.initial (fun i => (z i).direct)).actual

theorem indexed : Indexed Γ (a := fun i => (z i).active) (fun i => (z i).index) :=
  h.active.index h.fund (fun i => (z i).width)

end Visible
end Decomposition
end Local

end Node

end GI.LogSquared.FrameRAM
end
