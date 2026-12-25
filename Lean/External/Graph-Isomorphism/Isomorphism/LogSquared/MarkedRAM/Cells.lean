module

public import Isomorphism.LogSquared.MarkedRAM.Panel
public import Isomorphism.LogSquared.MarkedRAM.Address
public import Isomorphism.LogSquared.MarkedRAM.Suffix

@[expose] public section

/-! # Closure of the perfect case under the actual live table provider -/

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

open TowerPlay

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

open GI.Vector.Affine (Principal)
open GI.Faithful.Ordinary.Elementary
attribute [local instance] Task.finiteImage

local notation "site" => stationAt main cov pol B r A D a b x h z E P f e
local notation "here" => root main cov pol B r A D a b x h E P f e
variable (extra : (netAt (networks main cov pol B r A D a b) x h).X.Job → Prop)

set_option maxHeartbeats 570000 in
theorem filled (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (yes : MarkedWires N E Stages.marked)
    (ok : ∀ v, extra (Stages.marked.place v)) :
    Cells main cov pol B r A D a b x h z E P f e extra (preliminary main here) := by
  intro g H hs ht hg q hi ha hq y hn
  let t := GI.LogSquared.Affine.select y (y.orbitRep (q.task.gamma H) (Active.base q y)) main
  have k := open_channel N h E P f e z extra Stages.marked q ha hi ht hs hg le_rfl y hn t yes ok
  let U := seeds H hs ht hg q hi ha hq y hn
  have covered := combine N h E P f e z extra q y hn t
    (Active.send q ha hi main hs ht hg le_rfl Stages.marked y hn t) fee U k
  apply covered.imp
  intro ans s result ord ha' he
  obtain ⟨suffix,⟨c,out,log⟩,order⟩ := result
  let w := (U.body.run (x.supply P f e)).val
  change record main here (branch (childInput (x := x) H ht) q y hn ord ha) rfl ans s
  unfold record
  with_reducible refine ⟨w.1,earlyLog N h E P f e q y U,w.2,?_,c,?_,?_⟩
  · have hpanel := has_panel main cov pol B r A D a b x h z E P f e H hs ht hg q hi ha hq y hn hf ord
    with_reducible exact hpanel
  · with_reducible exact out
  · refine order.trans (congrArg (earlyLog N h E P f e q y U ++ ·) (log.trans ?_))
    let R : MarkedChart.Source := ⟨branch (childInput (x := x) H ht) q y hn ord ha, main, w⟩
    with_reducible exact match_slips R c

end GI.LogSquared.Wide.Wire.LinearPlay
end
