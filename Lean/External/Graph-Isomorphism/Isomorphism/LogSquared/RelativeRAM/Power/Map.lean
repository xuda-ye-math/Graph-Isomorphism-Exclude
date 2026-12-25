module

public import Isomorphism.LogSquared.RelativeRAM.Power.Hop

@[expose] public section

/-! # Compute an entire level from static descriptions and a live grid -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativePowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.LogSquared.Wide.Wire.RelativeRun GI.ChiefStep
open GI.RAM.Quartic.Aligned.Common
open GI.Graph.FirstPlans.Frame.Layers (packet columns)
open GI.Quartic.OrdinaryRAM (Call)

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.ShortRead
open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Graph.FirstPlans.Frame.Layers (legend parentData header parent_header alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.First.Quartic

open GI.RAM.First.Quartic
variable {y : α → Fiber}

structure MapData (Γ : Formula.Context α) {y : α → Fiber} (u : ∀ i, Hop (y i)) : Prop where
  fromRows : Num Γ (fun i => (u i).l)
  incidences : Num Γ (fun i => (u i).n)
  parent : LabelScheme.Parents Γ (fun i => (u i).q.parent)
  columns : Word Γ (fun i => header (y i).D.base (u i).ρ)
  tags : Word Γ (fun i => legend (u i).p)
  nodes : Word Γ (fun i => legend (u i).r)
  profile : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, Fin (u (e i)).m, Num Δ (fun i => (a i).val) →
      Profile Δ (fun i => (u (e i)).blank.tag (a i))

namespace MapData
variable {u : ∀ i, Hop (y i)} (h : MapData Γ u)
include h

theorem play (live : Physical Γ (fun i => (y i).X)) (coord : Coordinates Γ y)
    (z : ∀ i, Cells (y i).H (u i).l)
    (w : Word Γ (fun i => Focus.grid (y i).D.base (z i))) :
    Plays Γ (fun i => (y i).X.log ((u i).send (z i)))
      (fun i => Focus.grid (y i).D.base ((u i).result (z i))) := by
  have grid := copy_grid (y := y) (ρ := fun i => (u i).ρ) (σ := fun i => (u i).α₀)
    (fun i => (u i).q) z coord.size h.incidences h.fromRows h.parent w
  have t := with_header (y := y) (ρ := fun i => (u i).ρ)
    (M := fun i => Star.leaves (u i).q (z i)) h.columns grid
  have k : Tagged Γ (fun i => (u i).burst (z i)) := by
    refine ⟨⟨live,coord,t,h.tags⟩,h.nodes,?_⟩
    intro β Δ e inc a ha
    exact h.profile inc a ha
  exact k.fan

end MapData

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
