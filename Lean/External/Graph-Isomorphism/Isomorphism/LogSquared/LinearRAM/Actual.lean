module

public import Isomorphism.LogSquared.LinearRAM.Delivery

@[expose] public section

/-! # Deliveries produced by the real principal controller -/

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
local notation "QueryAt" => GI.LogSquared.Wide.Principal.Question q ha

variable {n work calls : ℕ} (U : Focused.Early.Space x.F c w u n l)
    (T : Focused.TablesAt x.F c w u n work calls)
    (hm : (GI.Faithful.Ordinary.Matching.packet Available.extent).eval (Scales.mk x.d).P g.measure ≤ n)

local notation "current" => schedule go q ha main ht hs portsAt U T hm
local notation "logAt" => path N h E P f e z q ha ht hs portsAt U T hm

variable (fee : ℕ) (v : q.task.leaf.frame.V)
    (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (yes : Matches N E inc)
local notation "office" => Sweep.Station.port (Job.Late.station N h E P f e U T fee)

include hf yes

def delivered : Delivery q ha ht v x.j.measure office where
  ans := (current).answer supply
  script := logAt
  children := children N h E P f e z q ha hi ht hs hg edge inc U T hm yes
  tables := fun I allowed =>
    exchange N h E P f e z q ha ht hs portsAt U T hm fee I allowed hf none
  valid := correct N h P f e z q ha ht hs portsAt U T hm v hf
  short := schedule_short go q ha main ht hs portsAt U T hm supply

theorem actual_linear (hv : q.task.leaf.job.origin = some v)
    (ok : ∀ t, extra (inc.place (addr t))) :
    Supported N h E P f e z extra (controller go q ha main ht hs portsAt U T hm v hv)
      (Linear x.j.measure office (childInput (x := x) H ht) q v hv) := by
  apply supported N h E P f e z extra q ha ht hs portsAt U T hm v hv
    (retains N h z extra q ha hi ht hs hg edge inc ok)
  exact ⟨ha,delivered N h E P f e z q ha hi ht hs hg edge inc U T hm fee v hf yes,rfl,rfl⟩

end GI.LogSquared.Wide.Wire.LinearPlay
end
