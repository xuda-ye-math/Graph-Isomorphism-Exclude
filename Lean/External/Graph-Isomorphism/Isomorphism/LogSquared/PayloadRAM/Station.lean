module

public import Isomorphism.LogSquared.PayloadRAM.Channels

@[expose] public section

/-! # Reusing the comparison program on the parent channels -/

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

variable (P : Projections (Top.policy A D) CompactPlay.width) (f : Responses) (e : ℕ)
local notation "net" => networks main cov pol B r A D a b

open VectorEntry.Carrier Payload
set_option maxHeartbeats 840000
set_option maxRecDepth 3200
variable (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
local notation "N" => netAt (networks main cov pol B r A D a b) x h
local notation "T" => networkTree N h
local notation "E" => carrier main cov pol B r A D a b x h
local notation "cost" => Cost.workFee x.j b
local notation "spaceAt" => Early.ready x.F A D breadth le_rfl
local notation "tableAt" => Hierarchy.atOrigin cost main CompactPlay.order r x.hd (pay b x)

abbrev hosting : Host Top.depth :=
  ⟨x,Top.policy A D,Top.span Top.depth,Early.sources Top.depth (Top.span Top.depth),
    _,_,_,spaceAt,tableAt,cost,x.supply P f e,(T).program,supply_good hf,network_good N h P e hf⟩

theorem host_program {y : α → Wire.Job} (read : Job.Reads Γ y)
    (hard : ∀ i, Stair.Hard (y i).F (y i).hd (Top.policy A D)) :
    Host.Shown Γ (fun i => hosting main cov pol B r A D a b P f e hf (y i) (hard i)) := by
  refine ⟨read.degree,read.scale,(Num.const Γ 16).add read.packet.length,?_⟩
  have eq : (fun i => (hosting main cov pol B r A D a b P f e hf (y i) (hard i)).port) =
      fun i => root main cov pol B r A D a b (y i) (hard i)
        (carrier main cov pol B r A D a b (y i) (hard i)) P f e := by
    funext i
    dsimp only [Host.port,hosting,root,Sweep.Station.port,Job.Late.station]
    unfold Local.outside
    dsimp only [Host.W,Job.Format.wire,Job.encoding,CompactPlay.width,depth,Top.policy]

  rw [eq]
  intro β Δ g inc
  exact at_parent (y := y) main cov pol B r A D a b hard
    (fun i => carrier main cov pol B r A D a b (y i) (hard i)) P f e hf read g inc

end GI.LogSquared.Wide.Wire.LinearPlay
end
