module

public import Isomorphism.LogSquared.LinearRAM.Ports
public import Isomorphism.First.Quartic.First.Linear.Jobs.Active

@[expose] public section

/-! # Principal auxiliary packets with the existing vector and chart encodings -/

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

open GI.Quartic.Large.Linear
open GI.Faithful.Ordinary.Elementary
open GI.LogSquared.Wide.Principal
attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d L : ℕ} {j g : Internal d} {H : Frame g} {R : Frame j} {hd : 5 ≤ d}

def payload (m : ℕ) (q : Item H hd) (ha : ¬ q.task.topOnly H) (ht : H.Exact) :
    ∀ t : GI.LogSquared.Wide.Principal.Question q ha, Jobs.Packet t.Reply
  | .compare a s t =>
    Jobs.vectorPacket (q.task.comparisonFrame H a) (q.task.comparisonInput H q.inside ha ht a)
      m s t
  | .probe a =>
    let unit := (1 : (GI.Abelian.Types.component a).operators)
    Jobs.vectorPacket (q.task.probeFrame H a) (q.task.kernelInput H q.inside ha a) m unit unit
  | .preliminary b₀ y _ =>
    Jobs.chartPacket (q.task.principalDirect H q.inside ha ht b₀)
      (q.task.principalLayout H q.inside ha ht b₀) (q.task.principalGenerators H q.inside ha)
      (q.task.top H).range.subtype m (q.task.gamma H).length y

def packet (v : GI.LogSquared.Wide.Principal.Packet R L hd) : Jobs.Packet v.question.Reply :=
  payload j.measure v.item v.live v.exact v.question

def packetsWire (R : Frame j) (L : ℕ) (hd : 5 ≤ d) :
    AuxWire (GI.LogSquared.Wide.Principal.packets R L hd) :=
  ⟨fun v => (packet v).input,fun v => (packet v).output⟩

end GI.LogSquared.Wide.Wire.LinearPlay
end
