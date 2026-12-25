module

public import Isomorphism.LogSquared.GuardRAM.Needed
public import Isomorphism.LogSquared.GuardRAM.Trace
public import Isomorphism.LogSquared.MarkedRAM.After

@[expose] public section

/-! # Ordinary rows transmit the strengthened invariant to every actual successor -/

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

local notation "here" => root main cov pol B r A D a b x h E P f e
local notation "safe" => allowed main cov pol B r A D a b x h

set_option maxHeartbeats 910000 in
theorem ordinary_steps (T : AuxWire (VectorEntry.extra x.F depth))
    (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j)) :
    InnerSteps N h P f e z safe := by
  let E := fixed main cov pol B r A D a b x h T
  let U := root main cov pol B r A D a b x h E P f e
  let M := preliminary main U
  let L := withTop main M U
  let C := withLinear L U
  let D₀ := CompactPlay.solver main cov pol B
  have cells : Cells main cov pol B r A D a b x h z E P f e safe M :=
    filled main cov pol B r A D a b x h z E P f e safe hf
      ⟨fun _ => rfl,fun _ _ => rfl⟩ (fun _ => True.intro)
  have rem : Others main cov pol B r A D a b x h z E P f e safe L :=
    others main cov pol B r A D a b x h z E P f e safe M cells
  have need := supported_rows main cov pol B r A D a b x h z E P f e L hf
    (matches_tagged main cov pol B r A D a b x h _ _) rem
  have sites := Job.Link.sites N h E P f e z safe D₀ (continuation main cov pol B r A D a b x h z) C.result need
  have parts := Job.Link.linked fee r A D CompactPlay.order breadth le_rfl (pay b x)
    (comparison r a b B.fee) (frequency r) N h z enough (D₀ x.d)
    (CompactPlay.priced main cov pol B _) (CompactPlay.exponent r a b B.fee) (continuation main cov pol B r A D a b x h z) E P f e safe _
    (CompactPlay.linked main cov pol B r A D a b x h z) sites
  exact (Job.Late.row_legs N h E P f e z safe _ parts.1 hf parts.2.1).1

end GI.LogSquared.Wide.Wire.LinearPlay
end
