module

public import Isomorphism.LogSquared.TowerRAM.Fragment
public import Isomorphism.LogSquared.LinearRAM.High

@[expose] public section

/-! # The ordinary station determines the top and cell vector services -/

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

def setup : TowerPlay.Setup where
  d := x.d
  hd := x.hd
  j := x.j
  R := x.F
  e := depth
  y := z
  main := main
  cov := cov
  pol := pol
  A := A
  C := D
  r := r
  w := CompactPlay.width
  u := Early.sources depth CompactPlay.width
  b := budget b
  «fee» := Cost.workFee x.j b
  hw := breadth
  hu := le_rfl
  he := CompactPlay.order
  hf := pay b x
  hr := room
  f := x.supply P f e
  script := Local.outside (encoding N h E).wire (x.supply P f e)

open TowerPlay
local notation "here" => root main cov pol B r A D a b x h E P f e
local notation "settings" => setup main cov pol B r A D a b x h z E P f e
variable (req : Equations.Request q 0) (ho : q.task.topOnly H)
local notation "upper" => upperAt main cov pol B r A D a b x h z H hs ht hg q req ho (req.large_top ht ho)

def request : TowerPlay.Upper settings :=
  ⟨g,H,hs.toEntry,ht,hg,q,req,ho⟩

end GI.LogSquared.Wide.Wire.LinearPlay
end
