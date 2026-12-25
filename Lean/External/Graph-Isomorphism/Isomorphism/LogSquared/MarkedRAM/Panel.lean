module

public import Isomorphism.LogSquared.MarkedRAM.Station
public import Isomorphism.LogSquared.GuardRAM.Charged
public import Isomorphism.LogSquared.MarkedRAM.Combined

@[expose] public section

/-! # The actual live prefix has the two visible fields of a panel -/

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
variable {g : Internal x.d} (H : Frame g) (hs : Mixed.Source z.frame H)
    (ht : H.Exact) (hg : g.measure ≤ Cost.extent x.j depth ^ 10)
    (q : Item H x.hd) (hi : Inside (childInput (x := x) H ht) q)
    (ha : ¬ q.task.topOnly H) (hq : Equations.Hard q 0) (y : q.task.leaf.job.Seed)
    (hn : ¬ Principal q.task.leaf.frame.action q.task.leaf.job.f)

local notation "stage" => childInput (x := x) H ht
local notation "first" => seeds H hs ht hg q hi ha hq y hn
local notation "sup" => x.supply P f e
local notation "tagAt" => GI.LogSquared.Affine.select y
  (y.orbitRep (q.task.gamma H) (Active.base q y)) main

abbrev chartGrid : TowerPlay.Grid site :=
  ⟨g,H,hs,hg,le_rfl,q,ha,y,hn⟩

local notation "sq" => chartGrid main cov pol B r A D a b x h z E P f e H hs hg q ha y hn

set_option maxRecDepth 3300 in
set_option maxHeartbeats 420000 in
theorem has_panel (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (ord : q.task.Ordered) :
    Panel.Result here (branch stage q y hn ord ha)
      ((first).body.run sup).val.1 rfl main depth (earlyLog N h E P f e q y first)
      ((first).body.run sup).val.2 := by
  have good := station_good main cov pol B r A D a b x h z E P f e hf
  have seen := (sq).paid_panel ht x.j.measure ord hi hq good
  dsimp only [earlyLog,seedsAt,chartGrid,TowerPlay.Grid.offered,stationAt,
    TowerPlay.Grid.source,branch,childInput,TowerPlay.Setup.port,TowerPlay.Setup.provider,
    root,Job.Late.station,Sweep.Station.port,Sweep.Port.output,Sweep.Port.log,
    cellCount,cellWork,Limited,Top.policy,CompactPlay.width,depth] at seen ⊢
  with_reducible exact seen

end GI.LogSquared.Wide.Wire.LinearPlay
end
