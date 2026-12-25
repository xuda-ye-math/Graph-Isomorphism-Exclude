module

public import Isomorphism.LogSquared.RelativeRAM.Bundle.Motion

@[expose] public section

/-! # Raw input to the three orbit boards -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeBundlePlay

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
open GI.LogSquared.Wide.Wire.RelativePowerPlay
open GI.RAM.First.Affine.Chart.Letters
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Star.Flags
structure Raw (Γ : Formula.Context α) (v : α → Diagram) : Prop where
  rows : LabelScheme.Actions Γ (fun i => (v i).x.D.base) (fun i => (v i).ρ)
  factors : LabelScheme.Actions Γ (fun i => (v i).x.D.base) (fun i => (v i).τ)
  gens : ∀ {β : Type} {Δ : Formula.Context β} {e : β → α}, Inclusion Γ Δ e →
    ∀ a : ∀ i, Fin (v (e i)).k, Num Δ (fun i => (a i).val) →
      PermList Δ (fun i => ((v (e i)).F.gens (a i)).map (v (e i)).x.D.base.action)

variable {v : α → Diagram}

theorem Raw.pull (h : Raw Γ v) {β : Type} {Δ : Formula.Context β} {e : β → α}
    (inc : Inclusion Γ Δ e) : Raw Δ (fun i => v (e i)) := by
  refine ⟨h.rows.pull e inc.port inc.value,h.factors.pull e inc.port inc.value,?_⟩
  intro γ Λ f r
  exact h.gens (Δ := Λ) (e := e ∘ f)
    ⟨r.port ∘ inc.port,fun j i => (r.value _ _).trans (inc.value j (f i))⟩

theorem Raw.masks (h : Raw Γ v) : Num Γ (fun i => 2^(v i).k) :=
  (Cap.capped h.rows.degree h.factors.degree).congr fun i => min_eq_right (v i).hk

abbrev finCode {k : ℕ} (a : Fin k) := Codec.nat.put a.val ++ []

theorem range_list {k : α → ℕ} (hk : Num Γ k) :
    Archive.Visible Γ (fun _ => finCode) (fun i => List.finRange (k i)) := by
  let n := fun i => (List.finRange (k i)).length
  apply Archive.visible (hk.congr fun _ => List.length_finRange.symm)
  apply (Num.finIndex Γ n).put.congr
  intro i
  simp only [finCode,List.get_eq_getElem,List.getElem_finRange,Fin.val_cast,List.append_nil]

end GI.LogSquared.Wide.Wire.RelativeBundlePlay
end
