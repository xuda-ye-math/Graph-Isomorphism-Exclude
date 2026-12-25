module

public import Isomorphism.LogSquared.LinearRAM.Envelope

@[expose] public section

/-! # The actual principal child sends a single typed packet -/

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
    (ha : ¬ q.task.topOnly H) (hi : q.Inside (H.partSlice (some false)) H.leftover)
    (ht : H.Exact) (hs : Mixed.Source z.frame H)
    (hg : g.measure ≤ Cost.extent x.j l ^ 10)
    (edge : q.task.LinearEdges H q.inside ha (Track.weight x.d l) z.frame)
    (inc : (GI.LogSquared.Wide.Principal.packets x.F l x.hd).Inclusion N.X)
local notation "portsAt" => ports q ha hi ht hs hg edge inc
local notation "addr" => address z q ha hi ht hs hg edge
local notation "portAt" => GI.LogSquared.Wide.Principal.send q ha hi ht hs hg edge inc
local notation "supply" => x.supply P f e

open GI.Quartic.Large.Linear
def message {Y : Type} (p : Jobs.Packet Y) (y : Y) : Script :=
  [(true :: true :: true :: false :: p.input,p.output y)]

theorem channel (yes : Matches N E inc) (v : GI.LogSquared.Wide.Principal.Question q ha) :
    ticket N h E P f e z (portAt v) =
      message (payload x.j.measure q ha ht v) (replyAt N h P f e z (portAt v)) := by
  exact congrArg (fun p => [p]) (encoded N h E P f e inc yes (addr v))

end GI.LogSquared.Wide.Wire.LinearPlay
end
