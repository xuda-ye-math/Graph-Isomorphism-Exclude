module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Frame

@[expose] public section

/-! # Preserving all intermediate exchanges and restoring the terminal coset -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeJointPlay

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

open GI.LogSquared.Wide.Wire.RelativeFactorPlay
open GI.Quartic.TableRAM.Primitive (Parsed parse)
open GI.Quartic.TableRAM.Primitive

open GI.Quartic.TableRAM (Session)
open GI.RAM.ShortRead
namespace Task
variable (z : Task) (r : Rates)

abbrev answer := (z.worker r).run (z.session r).f

theorem trace : z.x.X.log (z.reported r) = (z.session r).visible (z.worker r) := by
  unfold Sweep.Port.log events
  simp only [reported,Work.marked,OneSided.alternating,OneSided.compare,
    Query.requests,Query.requests_bind,List.append_nil]
  exact events_substitute (z.worker r) (z.relay r) z.x.X.f z.x.X.script

theorem result : z.x.X.output (z.reported r) =
    shrink z.x.D.base (z.A.restore z.x.D (z.project.descend (z.answer r))) := by
  simp only [Sweep.Port.output,reported,Work.marked,OneSided.alternating,OneSided.compare,Query.run,Query.run_bind]
  exact congrArg (fun b => shrink z.x.D.base (z.A.restore z.x.D (z.project.descend b)))
    (Query.run_substitute (z.relay r) z.x.X.f (z.worker r))

end Task

namespace Visible
variable {z : α → Task} (v : Visible Γ z) (r : Rates)
include v

theorem restore (h : Word Γ (fun i =>
    Pullback.reply (z i).project.base.action ((z i).answer r))) :
    Word Γ (fun i => (z i).x.result ((z i).reported r)) := by
  let _ : ∀ i, Group (z i).link.J := fun i => (z i).link.J.toGroup
  have sent := v.link.seen.descend (fun i => (z i).answer r) h
  exact (v.data.compress (fun i => (z i).project.descend ((z i).answer r)) sent).congr
    (fun i => congrArg (z i).x.reply ((z i).result r).symm)

end Visible

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
