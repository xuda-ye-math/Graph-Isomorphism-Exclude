module

public import Isomorphism.LogSquared.PayloadRAM.Convert
public import Isomorphism.LogSquared.PayloadRAM.Pieces

@[expose] public section

/-! # Assembling the three replay laws into a single tagged program -/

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
local notation "baseAt" => hosting main cov pol B r A D a b P f e hf x h

open GI.Quartic.Large.Linear

def Handles (k : Jobs.Kind) (R : Host Top.depth → Stack.Rule) : Prop :=
  Payload.Reads R ∧
  ∀ (x : Wire.Job) (h : Stair.Hard x.F x.hd (Top.policy A D))
    (z : (netAt (networks main cov pol B r A D a b) x h).X.Job),
    allowed main cov pol B r A D a b x h z → (atJob z).kind = k →
    (hosting main cov pol B r A D a b P f e hf x h).Writes
      (R (hosting main cov pol B r A D a b P f e hf x h)) z
      ((netAt (networks main cov pol B r A D a b) x h).extra z
        ((networkTree (netAt (networks main cov pol B r A D a b) x h) h).program.recall (.inr z)))

local notation "supported" => Handles main cov pol B r A D a b P f e hf

theorem parts {v c t : Host Top.depth → Stack.Rule}
    (hv : supported .vector v) (hc : supported .chart c) (ht : supported .attachment t) :
    Payloads main cov pol B r A D a b P f e := by
  intro β Δ y read hard
  let o := fun i => hosting main cov pol B r A D a b P f e hf (y i) (hard i)
  refine ⟨fun i => Payload.combine v c t (o i),Payload.uniform hv.1 hc.1 ht.1
    (host_program main cov pol B r A D a b P f e hf read hard),?_⟩
  intro i
  apply Carried.paid main cov pol B r A D a b P f e hf
  intro z valid
  cases hk : (atJob z).kind with
  | vector => exact (o i).deliver hk (hv.2 _ _ z valid hk)
  | chart => exact (o i).deliver hk (hc.2 _ _ z valid hk)
  | attachment => exact (o i).deliver hk (ht.2 _ _ z valid hk)

end GI.LogSquared.Wide.Wire.LinearPlay
end
