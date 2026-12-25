module

public import Isomorphism.LogSquared.RelativeRAM.Power.Installed

@[expose] public section

/-! # Use the identity target to read compressed columns before a trial -/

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

namespace Tag
variable (t : Tag)
theorem diagonal : ∃ z, t.choice t.a t.a = some z := by
  cases h : t.choice t.a t.a with
  | some z => exact ⟨z,rfl⟩
  | none =>
    have e := transporter_exact t.x.D.base t.σ t.a t.a
    rw [show transporter _ _ _ _ = _ from h] at e
    have one : (1 : t.x.H) ∈ {g | t.σ.act t.a g = t.a} := t.σ.act_one _
    rw [← e] at one
    exact (show False from one).elim

abbrev img := Star.imageList t.D.base t.child.action
abbrev localGroup := Star.partList t.D.base t.child.action t.S.part
abbrev imageRows := t.img.elements.map (fun g => g.val)
abbrev partRows := t.localGroup.elements.map (fun g => g.val.val)

theorem sub_length : t.partRows.length ≤ t.imageRows.length := by
  rw [partRows,imageRows,List.length_map,List.length_map]
  exact (Star.part_length _ _ _).trans (Star.image_length _ _).symm.le

end Tag

variable {t : α → Tag}
theorem TagData.columns (h : TagData Γ t) :
    Scan.Batch Γ (fun i => columns (t i).D.base (t i).child.action) := by
  choose z hz using fun i => (t i).diagonal
  exact h.columns_child (fun i => (t i).a) h.point z hz

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
