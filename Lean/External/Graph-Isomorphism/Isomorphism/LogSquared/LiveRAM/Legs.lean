module

public import Isomorphism.LogSquared.LiveRAM.Assembly

@[expose] public section

/-! # The unpriced programs at a reached interval -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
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

def upperAt := Equations.together main z hs.toEntry A D breadth le_rfl fee r
  CompactPlay.order (pay b x) allow ht hg go (pairs H hs.toEntry ht hg)

structure Legs : Prop where
  high : ∀ (req : Equations.Request q 0) ho, ok
    (upperAt main cov pol B r A D a b x h z H hs ht hg q req ho (req.large_top ht ho))
    (C.top stage q req ho)
  left : ∀ ha hq v hv hl hr, ok
    (vectors H hs ht hg q hi ha (edges q ha hi main hs ht) hq v hv hl hr)
    (C.linear stage q v hv)
  right : ∀ ha hq y hn,
    let mark := GI.LogSquared.Affine.select y (y.orbitRep (q.task.gamma H) (base q y)) main
    ok (Active.perfect go q y hn mark (seeds H hs ht hg q hi ha hq y hn)
        (send q ha hi main hs ht hg le_rfl Stages.marked y hn mark) fee)
      (C.perfect stage q y hn)

end GI.LogSquared.Wide.Wire.LivePlay
end
