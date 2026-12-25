module

public import Isomorphism.LogSquared.LinearRAM.Replay

@[expose] public section

/-! # Separating the two remaining affine branches -/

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

open GI.Quartic.OrdinaryRAM.Regular.ElementaryControl

def withLinear (C : Contracts) (p : Sweep.Port) : Contracts :=
  { C with linear := ShortPrincipal.atPort p }

variable (main : GI.CFSG) (cov : CoverFacts) (pol : PolarFacts) (B : Cyclic.Block)
    (r : GI.Tables.Rates) (A D : Monomial) (a b : ℕ)
    (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
    (z : x.OrdinaryAt depth)
local notation "N" => netAt (networks main cov pol B r A D a b) x h
local notation "go" => ordinaryCalls N h z
local notation "fee" => Cost.workFee x.j b
local notation "vectors" => vectorsAt main cov pol B r A D a b x h z
local notation "seeds" => seedsAt main cov pol r A D b x z
local notation "pairs" => pairsAt main cov pol r A D b x z
local notation "mid" => Top.inner r depth CompactPlay.width (budget b)
local notation "bound" => CompactPlay.calls r
variable (E : AuxWire (netAt (networks main cov pol B r A D a b) x h).X)
    (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses) (e : ℕ)
    (extra : (netAt (networks main cov pol B r A D a b) x h).X.Job → Prop)
    (C : Contracts)
    {g : Internal x.d} (H : Frame g) (hs : Mixed.Source z.frame H)
    (ht : H.Exact) (hg : g.measure ≤ Cost.extent x.j depth ^ 10)
    (q : Item H x.hd) (hi : Inside (childInput (x := x) H ht) q)

local notation "stage" => childInput (x := x) H ht
local notation "ok" => Supported N h E P f e z extra
local notation "selected" => main
open GI.LogSquared.Wide.Active (base send edges)

structure Remaining : Prop where
  high : ∀ (req : Equations.Request q 0) ho, ok
    (upperAt main cov pol B r A D a b x h z H hs ht hg q req ho (req.large_top ht ho))
    (C.top stage q req ho)
  right : ∀ ha hq y hn,
    let mark := GI.LogSquared.Affine.select y (y.orbitRep (q.task.gamma H) (base q y)) main
    ok (Active.perfect go q y hn mark (seeds H hs ht hg q hi ha hq y hn)
        (send q ha hi main hs ht hg le_rfl Stages.marked y hn mark) fee)
      (C.perfect stage q y hn)

local notation "here" => root main cov pol B r A D a b x h E P f e
local notation "rest" => Remaining main cov pol B r A D a b x h z E P f e extra C

def Others : Prop :=
  ∀ {v : Internal x.d} (F : Frame v) (en : Mixed.Source z.frame F) (he : F.Exact)
    (small : v.measure ≤ Cost.extent x.j depth ^ 10) (p : Item F x.hd)
    (hit : Inside (childInput (x := x) F he) p), rest F en he small p hit

theorem frames (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (yes : Matches N E Stages.linear)
    (valid : ∀ t : GI.LogSquared.Wide.Principal.Packet x.F depth x.hd,
      extra (Stages.linear.place t))
    (others : Others main cov pol B r A D a b x h z E P f e extra C) :
    Frames main cov pol B r A D a b x h z E P f e extra (withLinear C here) := by
  intro v F en he small p hit
  have both := others F en he small p hit
  exact ⟨both.high,installed main cov pol B r A D a b x h z E P f e extra
    F en he small p hit hf yes valid,both.right⟩

end GI.LogSquared.Wide.Wire.LinearPlay
end
