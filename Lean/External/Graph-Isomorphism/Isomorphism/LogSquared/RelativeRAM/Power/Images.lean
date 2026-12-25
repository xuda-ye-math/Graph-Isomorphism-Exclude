module

public import Isomorphism.LogSquared.RelativeRAM.Power.Self

@[expose] public section

/-! # Enumerate the ordered image by a capped scan rather than the ambient symmetric group -/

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

namespace TagData
variable {t : α → Tag} (h : TagData Γ t)
include h

theorem images {L : α → ℕ} (limit : Num Γ L)
    (bound : ∀ i, Nat.card (t i).child.action.toPerm.range ≤ L i) :
    PermList Γ (fun i => (t i).imageRows) := by
  let ρ := fun i => (t i).child.action
  let R := fun i => (t i).D.base
  let s := fun i => (R i).gens
  have c := TerminalLifts.all_word ρ (fun i => (R i).action) s (fun i => (R i).generated)
    (fun i => (Tables.Image.all_length _ _ _).le.trans (bound i))
    h.data.coord.size h.count limit h.columns
  apply Word.congr (First.Direct.Extension.right h.data.coord.size h.count c)
  intro i
  unfold Tag.imageRows Tag.img Star.imageList
  simp only [List.map_map]
  rfl

end TagData

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
