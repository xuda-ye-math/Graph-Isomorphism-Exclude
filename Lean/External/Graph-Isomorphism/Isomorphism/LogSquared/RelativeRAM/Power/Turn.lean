module

public import Isomorphism.LogSquared.RelativeRAM.Power.Keeper

@[expose] public section

/-! # Act on the target index and shift the answer in opposite directions -/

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
variable {c : α → Cut}

namespace CutData
variable (h : CutData Γ c)
include h

theorem restore (z : ∀ i, (c i).y.Value) (w : Word Γ (fun i => (c i).y.reply (z i))) :
    Word Γ (fun i => (c i).x.reply (Star.restore (σ := (c i).σ) (a := (c i).a)
      (c i).R (c i).g (z i))) := by
  apply (Adjusted.shift_word false h.coord.size h.shift w).congr
  intro i
  change Adjusted.shift false _ _ (First.Meet.tag ((z i).map (GeneratorCoset.project
    (c i).D.base.action))) = First.Meet.tag
      ((Fixed.shift (c i).g ((c i).D.send (z i))).map (GeneratorCoset.project (c i).R.action))
  erw [Adjusted.shift_eq,Fixed.shift_project,(c i).D.send_project (z i)]
  rfl

variable (a b : ∀ i, (c i).row) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))
include ha hb

theorem adjusted : Word Γ (fun i => (c i).x.reply ((c i).adjusted (a i) (b i))) := by
  let t := fun i => (c i).table
  have act : LabelScheme.Actions Γ (fun i => (c i).R) (fun i => (c i).ρ) :=
    ⟨h.coord.size,Restrict.rows_num (t := t) h.table,Restrict.columns_word (t := t) h.table⟩
  have j := act.move (fun i => (c i).g) h.shift b hb
  have cell := Restrict.select_word (t := t) h.table (u := a) (v := fun i => (c i).moved (b i)) ha j
  apply (Adjusted.shift_word true h.coord.size h.shift cell).congr
  intro i
  let z := (c i).M (a i) ((c i).moved (b i))
  change Adjusted.shift true _ _ (First.Meet.tag (z.map (GeneratorCoset.project
    (c i).R.action))) = First.Meet.tag
      ((Fixed.shift (c i).g⁻¹ z).map (GeneratorCoset.project (c i).R.action))
  rw [Adjusted.shift_eq,Fixed.shift_project,map_inv]
  rfl

end CutData

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
