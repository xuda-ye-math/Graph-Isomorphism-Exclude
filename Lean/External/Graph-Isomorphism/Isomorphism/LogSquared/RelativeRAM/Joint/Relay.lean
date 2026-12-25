module

public import Isomorphism.LogSquared.RelativeRAM.Joint.Enlarge
public import Isomorphism.LogSquared.RelativeRAM.Joint.Decode

@[expose] public section

/-! # Forwarding the two operands and identifying the restored answer -/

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

variable (w : WreathRequest z.x.k (z.x.G × z.extra.group))

abbrev channel (h : w.q ≤ z.x.X.d) : Channel := ⟨z,w,h⟩

theorem step (h : w.q ≤ z.x.X.d) : (z.channel w h).step =
    (z.session r).script (SessionPort.tag _ w) := by
  change _ = z.x.X.log (OneSided.send z.port z.x.h.cap z.enlarged z.x.fee w.overBase)
  unfold OneSided.send
  erw [dite_eq_left (show w.overBase.problem.q ≤ z.x.X.d from h)]
  exact (List.append_nil (z.channel w h).step).symm

theorem response (h : w.q ≤ z.x.X.d) :
    (z.channel w h).response = (z.session r).response (SessionPort.tag _ w) := by
  change _ = w.overBase.problem.response (addAuxiliary z.enlarged w.overBase.extra)
    (z.x.X.output (OneSided.send z.port z.x.h.cap z.enlarged z.x.fee w.overBase))
  unfold OneSided.send
  erw [dite_eq_left (show w.overBase.problem.q ≤ z.x.X.d from h)]
  rfl

theorem skip (h : ¬w.q ≤ z.x.X.d) :
    [] = (z.session r).script (SessionPort.tag _ w) ∧
    [false] = (z.session r).response (SessionPort.tag _ w) := by
  let call := OneSided.send z.port z.x.h.cap z.enlarged z.x.fee w.overBase
  change [] = z.x.X.log call ∧ [false] = w.overBase.problem.response
    (addAuxiliary z.enlarged w.overBase.extra) (z.x.X.output call)
  unfold call
  unfold OneSided.send
  erw [dite_eq_right (show ¬w.overBase.problem.q ≤ z.x.X.d from h)]
  exact ⟨rfl,rfl⟩

end Task

end GI.LogSquared.Wide.Wire.RelativeJointPlay
end
