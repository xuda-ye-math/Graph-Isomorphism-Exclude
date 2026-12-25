module

public import Isomorphism.LogSquared.LinearRAM.Actual

@[expose] public section

/-! # The installed linear leg retains its actual prices and auxiliary calls -/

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
open LivePlay
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.Quartic.OrdinaryRAM (AuxWire)
open Job Job.Link Track CompactPlay

variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A D : Monomial) (a b : ℕ)
    (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
    (z : x.OrdinaryAt depth)
local notation "N" => netAt (networks main cov pol B r A D a b) x h
local notation "go" => ordinaryCalls N h z
local notation "fee" => Cost.workFee x.j b
variable (E : AuxWire (netAt (networks main cov pol B r A D a b) x h).X)
    (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses) (e : ℕ)
    (extra : (netAt (networks main cov pol B r A D a b) x h).X.Job → Prop)
    {g : Internal x.d} (H : Frame g) (hs : Mixed.Source z.frame H)
    (ht : H.Exact) (hg : g.measure ≤ Cost.extent x.j depth ^ 10)
    (q : Item H x.hd) (hi : Inside (childInput (x := x) H ht) q)

local notation "stage" => childInput (x := x) H ht
local notation "selected" => main
open GI.LogSquared.Wide.Active (base send edges)

local notation "service" => Hierarchy.atOrigin fee main CompactPlay.order r x.hd (pay b x)
local notation "space" => Early.ready x.F A D breadth le_rfl

abbrev root := Sweep.Station.port (Job.Late.station N h E P f e space service fee)

theorem installed
    (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (yes : Matches N E Stages.linear)
    (valid : ∀ t : GI.LogSquared.Wide.Principal.Packet x.F depth x.hd,
      extra (Stages.linear.place t))
    (ha : ¬ q.task.topOnly H) (hq : Equations.Hard q 0)
    (v : q.task.leaf.frame.V) (hv : q.task.leaf.job.origin = some v)
    (hl : v ≠ 0) (hr : q.task.leaf.job.target + v ≠ 0) :
    Supported N h E P f e z extra
      (vectorsAt main cov pol B r A D a b x h z H hs ht hg q hi ha
        (edges q ha hi main hs ht) hq v hv hl hr)
      (Linear x.j.measure (root main cov pol B r A D a b x h E P f e) stage q v hv) := by
  unfold vectorsAt GI.LogSquared.Wide.Principal.install
  apply Supported.price
  apply Supported.charge
  exact actual_linear N h E P f e z extra q ha hi ht hs hg (edges q ha hi main hs ht)
    Stages.linear space service (GI.LogSquared.Wide.Principal.room hg allow)
    fee v hf yes hv (fun _ => valid _)

end GI.LogSquared.Wide.Wire.LinearPlay
end
