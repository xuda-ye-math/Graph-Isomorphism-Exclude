module

public import Isomorphism.LogSquared.PayloadRAM.Station

@[expose] public section

/-! # The local and installed wires agree on all four channels -/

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

private theorem same_wire {F : Branch.{1,1,0}} {I : Type} {Y : I → Type}
    (p q : GI.Quartic.OrdinaryRAM.Wire F Y) (i : ∀ z, p.input z = q.input z)
    (o : ∀ z, p.output z = q.output z) (u : p.question = q.question) (v : p.answer = q.answer) :
    p = q := by
  cases p
  cases q
  have hi := funext i
  have ho := funext o
  simp only at hi ho u v
  cases hi; cases ho; cases u; cases v; rfl

theorem same_host : (baseAt).W = (encoding N h E).wire := by
  apply same_wire
  · rintro (z|z) <;> rfl
  · rintro (z|z) <;> rfl
  · rfl
  · rfl

def Carried (C : Code) :=
  ∀ z : (N).X.Job, allowed main cov pol B r A D a b x h z →
    (baseAt).records C z ((N).extra z ((T).program.recall (.inr z)))

theorem Carried.paid {C : Code}
    (ok : Carried main cov pol B r A D a b P f e hf x h C) :
    Paid main cov pol B r A D a b P f e x h C := by
  intro z _ hz
  have k := ok z hz
  unfold Host.records at k
  erw [same_host main cov pol B r A D a b P f e hf x h] at k
  exact k

end GI.LogSquared.Wide.Wire.LinearPlay
end
