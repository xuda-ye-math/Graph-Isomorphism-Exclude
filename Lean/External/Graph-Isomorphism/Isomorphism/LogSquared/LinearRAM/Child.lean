module

public import Isomorphism.LogSquared.LinearRAM.Channel

@[expose] public section

/-! # Wire replies and clipping for every non-table mark -/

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

def clip {d : ℕ} {g : Internal d} {F : Frame g} {hd : 5 ≤ d} (t : Item F hd)
    (no : ¬ t.task.topOnly F) : ∀ i : GI.LogSquared.Wide.Principal.Question t no,
    i.Reply → i.Reply
  | .compare _ _ _ => Linked.Input.clip (t.task.linearCounts F t.inside no).cover
  | .probe _ => Linked.Input.clip (t.task.linearCounts F t.inside no).cover
  | .preliminary _ _ _ => Linked.Input.clip (t.task.principalChart F t.inside no).width

def Children {d : ℕ} {g : Internal d} {F : Frame g} {hd : 5 ≤ d} (m : ℕ)
    (t : Item F hd) (no : ¬ t.task.topOnly F) (he : F.Exact)
    (ans : t.task.MarkedService F t.inside no) (script : t.task.Mark F t.inside no → Script) : Prop :=
  ∀ i : GI.LogSquared.Wide.Principal.Question t no, ∃ y : i.Reply,
    script i.mark = message (payload m t no he i) y ∧ ans i.mark = clip t no i y

end GI.LogSquared.Wide.Wire.LinearPlay
end
