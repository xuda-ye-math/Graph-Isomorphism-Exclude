module

public import Isomorphism.LogSquared.RelativeRAM.Power.Shell

@[expose] public section

/-! # A readable inner refinement with no assumptions on returned matrices -/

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
variable {v : α → Shell}

structure Layout (Γ : Formula.Context α) (v : α → Shell) : Prop where
  bound : Num Γ (fun i => (v i).V)
  degree : Num Γ (fun i => (v i).degree)
  parent : LabelScheme.Parents Γ (fun i => (v i).π.parent)
  leaf : Word Γ (fun i => header (v i).D.base (v i).τ)
  levels : Word Γ (fun i => plan (v i).T)

structure Description (Γ : Formula.Context α) (v : α → Shell) : Prop extends Layout Γ v where
  phys : Physical Γ (fun i => (v i).x.X)
  coord : Coordinates Γ (fun i => (v i).x)
  table : Word Γ (fun i => ((v i).cut 1).table.encode)
  count : Num Γ (fun i => (v i).m)
  top : Scan.Batch Γ (fun i => ((v i).cut 1).top)
  point : Num Γ (fun i => (v i).a.val)

namespace Description
variable (h : Description Γ v)
include h

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Description Δ (fun i => v (e i)) :=
  ⟨⟨h.bound.weaken inc,h.degree.weaken inc,Word.weaken h.parent inc,
    h.leaf.weaken inc,h.levels.weaken inc⟩,h.phys.pull inc,h.coord.pull inc,
    h.table.weaken inc,h.count.weaken inc,Word.weaken h.top inc,h.point.weaken inc⟩

theorem rows : Num Γ (fun i => (v i).n) :=
  Restrict.rows_num (t := fun i => ((v i).cut 1).table) h.table

theorem env : Env Γ (fun i => (v i).y) (fun i => (v i).V) :=
  ⟨h.phys,⟨h.coord.head⟩,h.bound⟩

theorem window (g : ∀ i, (v i).x.H)
    (hg : Scan.Table Γ (fun i => (v i).x.D.base.action (g i))) :
    WindowData Γ (fun i => (v i).whole (g i)) :=
  ⟨⟨h.phys,h.coord,h.table,h.count,h.top,h.point,hg⟩,h.rows,fun _ _ hw => hw⟩

end Description

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
