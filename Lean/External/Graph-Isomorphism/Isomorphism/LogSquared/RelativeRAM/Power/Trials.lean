module

public import Isomorphism.LogSquared.RelativeRAM.Power.Trial

@[expose] public section

/-! # Concatenate the actual outer scripts in the order of the point list -/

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
variable (v : Shell)
abbrev full := Collect.fill none v.trial (List.finRange v.m)
abbrev gather := Relay.send v.x v.full
abbrev list := v.x.X.output v.gather
abbrev solution := Star.solve v.x.D.base (port v.x) v.x.relations v.x.rel_exact v.P v.M
abbrev solve := Relay.send v.x v.solution

theorem at_index (j : Fin v.m) : v.list j = v.x.X.output (v.attempt j) := by
  unfold list gather attempt
  rw [Relay.run,Relay.run]
  exact Collect.at_index _ _ _ _ (List.mem_finRange _)

theorem requests : v.x.X.log v.gather =
    (List.finRange v.m).flatMap (fun j => v.x.X.log (v.attempt j)) := by
  unfold gather attempt Relay.send Sweep.Port.log Gate.send
  unfold events full
  erw [Query.requests_substitute,Collect.requests none v.trial
    (Gate.replies v.x.h.cap v.x.X.f),List.flatMap_assoc,List.flatMap_assoc]
  apply congrArg (List.flatMap · (List.finRange v.m))
  funext j
  erw [Query.requests_substitute,List.flatMap_assoc]
  rfl

theorem solve_trace : v.x.X.log v.solve = v.x.X.log v.gather := by
  unfold solve solution Star.solve
  rw [Relay.log]
  exact List.append_nil _

theorem solve_answer : v.x.X.output v.solve =
    shrink v.x.D.base (GeneratorCoset.merge ((List.finRange v.m).map v.list)) := by
  unfold solve solution Star.solve
  rw [Relay.output]
  rfl

end Shell

open GI.RAM.First.Quartic
variable {v : α → Shell}
namespace Description
variable (h : Description Γ v)
include h

theorem trials : Batch.Cells Γ (fun i j => (v i).x.X.log ((v i).attempt j))
    (fun i j => (v i).x.result ((v i).attempt j)) := by
  intro β Δ e port value j hj
  exact (h.pull (e := e) (Δ := Δ) ⟨port,value⟩).trial j hj

theorem gather : Plays Γ (fun i => (v i).x.X.log (v i).gather)
    (fun i => Focus.vector (v i).x.D.base (v i).list) := by
  apply (Plays.vector h.count h.trials).congr
  · exact fun i => (v i).requests.symm
  intro i
  unfold Focus.vector
  simp only [Shell.at_index]
  exact Batch.packed_codec (Payload.cosetCodec (v i).x.s).option
    (fun j => ((v i).x.X.output ((v i).attempt j)).map (GeneratorCoset.project (v i).x.D.base.action))

theorem solve : Plays Γ (fun i => (v i).x.X.log (v i).solve)
    (fun i => (v i).x.result (v i).solve) := by
  apply Plays.congr (h.gather.finish (v := fun i => (v i).x.result (v i).solve) ?_)
    (fun i => (v i).solve_trace.symm) (fun _ => rfl)
  intro β f w
  exact (Focus.merge (R := fun i => (v (f i)).x.D.base) (fun i => (v (f i)).list)
    (h.coord.size.reindex f) w).congr (fun i => congrArg (v (f i)).x.reply
      (v (f i)).solve_answer.symm)

end Description

end GI.LogSquared.Wide.Wire.RelativePowerPlay
end
