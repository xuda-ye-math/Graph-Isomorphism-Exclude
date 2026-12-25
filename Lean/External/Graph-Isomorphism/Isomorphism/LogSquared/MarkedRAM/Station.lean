module

public import Isomorphism.LogSquared.LinearRAM.Cells
public import Isomorphism.LogSquared.TowerRAM.PanelRun
public import Isomorphism.LogSquared.MarkedRAM.Contract

@[expose] public section

/-! # Matching the live table provider and the scripted orbit comparison -/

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

abbrev stationAt : TowerPlay.Setup where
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
  «fee» := fee
  hw := breadth
  hu := le_rfl
  he := CompactPlay.order
  hf := pay b x
  hr := LivePlay.room
  f := x.supply P f e
  script := Local.outside (encoding N h E).wire (x.supply P f e)

local notation "site" => stationAt main cov pol B r A D a b x h z E P f e

set_option maxRecDepth 3600 in
set_option maxHeartbeats 850000 in
theorem at_station : (site).port = root main cov pol B r A D a b x h E P f e := by
  dsimp only [root,Sweep.Station.port,Job.Late.station,Setup.port,Setup.provider,stationAt]
  rfl

set_option maxHeartbeats 800000 in
theorem station_good (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    ∀ q, Wide.valid q ((site).port.f q) :=
  by
    rw [at_station]
    exact rootGood N h E P f e (Early.ready x.F A D breadth le_rfl)
      (Hierarchy.atOrigin fee main CompactPlay.order r x.hd (pay b x)) fee hf

end GI.LogSquared.Wide.Wire.LinearPlay
end
