module

public import Isomorphism.LogSquared.RelativeRAM.Power.Inner

@[expose] public section

/-! # Compose both restricted passes before sending the answer back -/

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
variable (v : Shell) (g : v.x.H)
abbrev values := (v.whole g).rows
abbrev answer := v.x.X.output (v.sub (v.values g))
abbrev restored := Star.restore (σ := v.σ) (a := v.a) v.x.D.base g (v.answer g)
abbrev branch := Star.branch v.x.D.base (port v.x) v.x.relations v.x.rel_exact v.P v.M g
abbrev send := Relay.send v.x (v.branch g)

theorem trace : v.x.X.log (v.send g) =
    v.x.X.log (v.whole g).matrix ++ v.x.X.log (v.sub (v.values g)) := by
  unfold send branch Star.branch
  rw [Relay.log,Relay.log]
  exact congrArg (List.append _) (List.append_nil _)

theorem result : v.x.X.output (v.send g) = v.restored g := by
  unfold send branch Star.branch
  rw [Relay.output,Relay.output]
  rfl

end Shell

open GI.RAM.First.Quartic
variable {v : α → Shell}
namespace Description
variable (h : Description Γ v)
include h

theorem branch (g : ∀ i, (v i).x.H)
    (hg : Scan.Table Γ (fun i => (v i).x.D.base.action (g i))) :
    Plays Γ (fun i => (v i).x.X.log ((v i).send (g i)))
      (fun i => (v i).x.result ((v i).send (g i))) := by
  let z := fun i => (v i).values (g i)
  have k := h.window g hg
  have p := k.matrix.bind (r := fun i => (v i).x.X.log ((v i).sub (z i)))
    (v := fun i => (v i).y.reply ((v i).answer (g i)))
    (fun f w => (h.pull (e := f) (Δ := Γ.reindex f) ⟨id,fun _ _ => rfl⟩).inner
      (fun i => z (f i)) w)
  apply Plays.congr (p.finish (v := fun i => (v i).x.reply ((v i).restored (g i))) ?_)
    (fun i => ((v i).trace (g i)).symm)
    (fun i => congrArg (v i).x.reply ((v i).result (g i)).symm)
  intro β f w
  exact (k.cut.pull (e := f) (Δ := Γ.reindex f) ⟨id,fun _ _ => rfl⟩).restore
    (fun i => (v (f i)).answer (g (f i))) w

end Description

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
