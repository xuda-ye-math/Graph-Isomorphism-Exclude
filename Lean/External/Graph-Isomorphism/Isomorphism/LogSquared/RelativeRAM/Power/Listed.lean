module

public import Isomorphism.LogSquared.RelativeRAM.Power.Address

@[expose] public section

/-! # A listed power requires only static actions, sites, and its initial matrix -/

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
variable {v : α → Diagram}

structure Indexed (Γ : Formula.Context α) (v : α → Diagram) : Prop where
  phys : Physical Γ (fun i => (v i).x.X)
  coord : Coordinates Γ (fun i => (v i).x)
  rows : Num Γ (fun i => (v i).n)
  degree : Num Γ (fun i => (v i).k)
  count : Num Γ (fun i => (v i).count 0)
  bottom : LabelScheme.Parents Γ (fun i => ((v i).F.bottom (v i).ρ).parent)
  level : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ j : ∀ i, Fin (v (e i)).k, Num Δ (fun i => (j i).val) →
      MapData Δ (y := fun i => (v (e i)).x) (fun i => (v (e i)).atLevel (j i))

namespace Indexed
variable (h : Indexed Γ v) (c : ∀ i, Cells (v i).x.H (v i).n)
include h

theorem path : PathData Γ (y := fun i => (v i).x) (V := fun i => (v i).V)
    (fun i => (v i).start (c i)) := by
  refine ⟨⟨h.phys,h.coord,Cap.fixed_power (h.rows.add (Num.const _ 2)) 3⟩,h.degree,?_⟩
  intro β Δ e inc j hj
  have eq : (fun i => ((v (e i)).start (c (e i))).instruction (j i)) =
      (fun i => (v (e i)).atLevel (j i)) := funext fun i => (v (e i)).address (c (e i)) (j i)
  apply Eq.mpr (congrArg (fun a => MapData Δ (y := fun i => (v (e i)).x) a) eq)
  exact h.level inc j hj

theorem listed (w : Word Γ (fun i => Focus.grid (v i).x.D.base (c i))) :
    Plays Γ (fun i => (v i).x.X.log ((v i).send (c i)))
      (fun i => (v i).x.result ((v i).send (c i))) :=
  (h.path c).follow (copy_grid (y := fun i => (v i).x)
    (ρ := fun i => ((v i).nodes 0).tableAction) (σ := fun i => (v i).ρ)
    (fun i => (v i).F.bottom (v i).ρ) c h.coord.size h.count h.rows h.bottom w)

end Indexed

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
