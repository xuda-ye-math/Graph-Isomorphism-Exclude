module

public import Isomorphism.LogSquared.RelativeRAM.Power.Star

@[expose] public section

/-! # Both outcomes of the canonical parent transporter -/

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
namespace KnownStage
variable {v : α → Stage} (k : KnownStage Γ v)
include k

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    KnownStage Δ (fun i => v (e i)) := ⟨k.data.pull inc,k.cap.weaken inc⟩

variable (a b : ∀ i, Fin (v i).m) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))
include ha hb

theorem selected (y : ∀ i, (v i).x.Coset)
    (hy : ∀ i, (v i).choice (a i) (b i) = some (y i)) :
    Selected Γ (fun i => (v i).visit (a i) (y i).rep) := by
  have data := First.Align.Bundle.output_word (z := fun i => (v i).pair (a i) (b i))
    (k.data.bundle_word a b ha hb)
  apply from_scan k.data.phys k.data.coord _ k.cap
  · intro i
    exact (Option.some_get (Star.success (v i).x.D.base (v i).p (v i).limit (a i))).symm
  apply (data.drop (Num.const Γ 1)).congr
  intro i
  rw [(v i).output _ _ _ (hy i)]
  rfl

theorem play :
    Plays Γ (fun i => (v i).x.X.log ((v i).program (a i) (b i)))
      (fun i => (v i).x.result ((v i).program (a i) (b i))) := by
  apply Plays.option (RelativeRun.empty (x := fun i => (v i).x)
    (fun i => (v i).choice (a i) (b i)) (k.data.choice a b ha hb))
  · intro β e none
    apply (Plays.done (Word.bit (Γ.reindex e) false)).congr
    · intro i
      rw [Stage.none _ _ _ (none i)]
      rfl
    intro i
    rw [Stage.none _ _ _ (none i)]
    rfl
  intro β e y yes
  have h := k.pull (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩
  have s := h.selected (fun i => a (e i)) (fun i => b (e i)) (ha.reindex e) (hb.reindex e) y yes
  exact s.play.congr
    (fun i => congrArg (v (e i)).x.X.log ((v (e i)).found _ _ _ (yes i)).symm)
    (fun i => congrArg (v (e i)).x.result ((v (e i)).found _ _ _ (yes i)).symm)

end KnownStage

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
