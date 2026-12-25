module

public import Isomorphism.LogSquared.LinearRAM.Recorded

@[expose] public section

/-! # Exact chronological trace and validity for the stamped controller -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LinearPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.LogSquared.Wide.Principal (Schedule)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track
universe i
variable {l w u a b m : ℕ} {x : Wire.Job} {main : GI.CFSG} {c : Rules}
    (N : Net.{i} x main c w u l a b m) (h : Stair.Hard x.F x.hd c)
    (E : AuxWire N.X) (P : Projections c w) (f : Responses) (e : ℕ)
    (z : x.OrdinaryAt l) (extra : N.X.Job → Prop)

local notation "go" => ordinaryCalls N h z

open GI.Faithful.Ordinary.Elementary GI.FiniteAlgebra.Transport
open GI.LogSquared.Wide.Principal
attribute [local instance] Task.finiteImage
variable {g : Internal x.d} {H : Frame g} (q : Item H x.hd)
    (ha : ¬ q.task.topOnly H) (ht : H.Exact) (hs : Mixed.Source z.frame H)
    (A : q.task.LinearPorts H q.inside ha (Track.family x.F l N.X) (Sum.inl z))
    {n work calls : ℕ} (U : Focused.Early.Space x.F c w u n l)
    (T : Focused.TablesAt x.F c w u n work calls)
    (hm : (GI.Faithful.Ordinary.Matching.packet Available.extent).eval (Scales.mk x.d).P g.measure ≤ n)

local notation "plan" => schedule go q ha main ht hs A U T hm
local notation "record" => Logged N h E P f e z extra
local notation "one" => ticket N h E P f e z
local notation "keep" => anchor N h extra
local notation "dest" => nodeAt N h z

local notation "scriptAt" => path N h E P f e z q ha ht hs A U T hm
local notation "supply" => x.supply P f e

variable (v : q.task.leaf.frame.V) (hv : q.task.leaf.job.origin = some v)
local notation "run" => q.task.runStamped H q.inside ha ht v
local notation "answersAt" => Schedule.answer plan supply

set_option maxHeartbeats 240000 in
theorem supported (ok : Retains N h z extra q ha A)
    (spec : q.Reply → Script → Prop)
    (done : spec ((run).run answersAt) (events run answersAt scriptAt)) :
    Supported N h E P f e z extra
      (controller go q ha main ht hs A U T hm v hv) spec :=
  by
    refine substitute N h E P f e z extra plan run scriptAt
      (controller go q ha main ht hs A U T hm v hv) ?_ ?_ ?_ spec done
    · simp only [controller,Schedule.compose]
    · simp only [controller,Schedule.compose]
    · exact records N h E P f e z extra q ha ht hs A U T hm ok run

theorem guarded : (plan).Runs run supply :=
  q.task.stamped_guards H q.inside ha ht v answersAt
    (schedule_short go q ha main ht hs A U T hm supply)

theorem correct (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    ∀ t ∈ (run).requests answersAt, q.task.markGood H q.inside ha t (answersAt t) :=
  (plan).valid run supply (guarded N h P f e z q ha ht hs A U T hm v)
    (fun u _ => supply_good hf u) (fun _ _ _ => network_good N h P e hf _)

end GI.LogSquared.Wide.Wire.LinearPlay
end
