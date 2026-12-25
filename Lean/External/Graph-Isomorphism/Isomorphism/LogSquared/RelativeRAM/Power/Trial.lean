module

public import Isomorphism.LogSquared.RelativeRAM.Power.Branch

@[expose] public section

/-! # One genuine outer trial including failed transport -/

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

namespace Shell
variable (v : Shell) (b : Fin v.m)

abbrev choice := transporter v.x.D.base v.σ v.a b
abbrev trial := Star.trial v.x.D.base (port v.x) v.x.relations v.x.rel_exact v.P v.M b
abbrev attempt := Relay.send v.x (v.trial b)

theorem miss (no : v.choice b = none) : v.attempt b = .done none := by
  unfold attempt trial Star.trial
  rw [show transporter v.x.D.base v.σ v.a b = none from no]
  rfl

theorem hit (y : v.x.Coset) (ok : v.choice b = some y) : v.attempt b = v.send y.rep := by
  unfold attempt trial Star.trial
  rw [show transporter v.x.D.base v.σ v.a b = some y from ok]

end Shell

open GI.RAM.First.Quartic
variable {v : α → Shell}
namespace Description
variable (h : Description Γ v)
include h

variable (b : ∀ i, Fin (v i).m) (hb : Num Γ (fun i => (b i).val))
include hb

theorem choose : Word Γ (fun i => (v i).x.reply ((v i).choice (b i))) :=
  LowerOps.transport (fun i => (v i).x.D.base) (fun i => (v i).σ)
    (a := fun i => (v i).a) (b := b) h.coord.size h.count h.top h.point hb

theorem trial : Plays Γ (fun i => (v i).x.X.log ((v i).attempt (b i)))
    (fun i => (v i).x.result ((v i).attempt (b i))) := by
  have w := h.choose b hb
  apply Plays.option (RelativeRun.empty (x := fun i => (v i).x)
    (fun i => (v i).choice (b i)) w)
  · intro β e no
    apply (Plays.done (Word.bit (Γ.reindex e) false)).congr
    · intro i
      rw [Shell.miss _ _ (no i)]
      rfl
    intro i
    rw [Shell.miss _ _ (no i)]
    rfl
  intro β e y yes
  have k := h.pull (Δ := Γ.reindex e) (e := e) ⟨id,fun _ _ => rfl⟩
  have t := (w.reindex e).congr (fun i => congrArg (v (e i)).x.reply (yes i))
  have g := (First.Listed.Merge.rep_word k.coord.size t).congr
    (fun i => First.Listed.Merge.rep_eq (v (e i)).x.D.base (y i))
  exact (k.branch (fun i => (y i).rep) g).congr
    (fun i => congrArg (v (e i)).x.X.log ((v (e i)).hit _ _ (yes i)).symm)
    (fun i => congrArg (v (e i)).x.result ((v (e i)).hit _ _ (yes i)).symm)

end Description

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
