module

public import Isomorphism.LogSquared.LinearRAM.Settings

@[expose] public section

/-! # All live top-only requests preserve the network and have the stated transcript -/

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
open TowerPlay
local notation "here" => root main cov pol B r A D a b x h E P f e
local notation "settings" => setup main cov pol B r A D a b x h z E P f e
variable (req : Equations.Request q 0) (ho : q.task.topOnly H)
local notation "upper" => upperAt main cov pol B r A D a b x h z H hs ht hg q req ho (req.large_top ht ho)


set_option maxHeartbeats 60000 in
theorem top_supported :
    Supported N h E P f e z extra upper (atTop main here stage q req ho) := by
  have k := terminal N h E P f e z extra upper rfl
  refine ⟨k.1,_,k.2,?_⟩
  have inst := (request main cov pol B r A D a b x h z E P f e H hs ht hg q req ho).receipt
  simp only [atTop,root,Job.Late.station,Sweep.Station.port,LinearPlay.outside,
    LivePlay.upperAt,Equations.together,Fragment.terminal,childInput]
  simp only [TowerPlay.Upper.route,TowerPlay.Upper.pairs,TowerPlay.Upper.leaf,
    TowerPlay.Upper.T,TowerPlay.Upper.Z,request,setup,TowerPlay.Setup.port,
    TowerPlay.Setup.provider,ProjectedPlay.Route.solve] at inst
  simp only [Sweep.Port.log,Sweep.Port.output,Equations.numbering,LivePlay.pairsAt,
    CompactPlay.width,CompactPlay.depth,Top.policy] at inst ⊢
  exact inst

end GI.LogSquared.Wide.Wire.LinearPlay
end
