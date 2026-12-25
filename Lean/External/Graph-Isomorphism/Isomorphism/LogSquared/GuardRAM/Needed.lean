module

public import Isomorphism.LogSquared.LinearRAM.Others
public import Isomorphism.LogSquared.GuardRAM.Strong
public import Isomorphism.LogSquared.LinearRAM.Others
public import Isomorphism.LogSquared.CoreRAM.Visits

@[expose] public section

/-! # Ordering is needed only for affine items that occur in the trace -/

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

theorem guarded_leg (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (yes : Matches N E Stages.linear) (ord : q.task.Ordered)
    (rest : Remaining main cov pol B r A D a b x h z E P f e safe C H hs ht hg q hi) :
    Legs main cov pol B r A D a b x h z E P f e safe (withLinear C here) H hs ht hg q hi :=
  ⟨rest.high,guarded_vectors main cov pol B r A D a b x h z E P f e
    H hs ht hg q hi hf yes ord,rest.right⟩

theorem supported_rows (hf : ∀ d hd (j : Faithful.Input d), j.Good (f d hd j))
    (yes : Matches N E Stages.linear)
    (rest : Others main cov pol B r A D a b x h z E P f e safe C) :
    Needed N h E P f e z safe (continuation main cov pol B r A D a b x h z) (withLinear C here).result := by
  rw [exact_program]
  constructor
  · intro p hp hl t _
    have hi := LivePlay.original N h P f e z p hp
    exact LivePlay.combined main cov pol B r A D a b x h z E P f e safe (withLinear C here) z.frame
      (Mixed.Source.direct _) z.exact (Equations.regular main z) p hi
      (guarded_leg main cov pol B r A D a b x h z E P f e C _ _ _ _ p hi hf yes
        (Pieces.ordered ((N).fee z) (Job.legs N h z) _ _ hp) (rest _ _ _ _ p hi)) _
  · intro v p hp hl t _
    have hi := LivePlay.doubled N h P f e z v p hp
    exact LivePlay.combined main cov pol B r A D a b x h z E P f e safe (withLinear C here) (z.frame.originalFrame v)
      (Mixed.Source.copy _ v) (z.frame.original_top z.exact v) (Equations.copied main z v) p hi
      (guarded_leg main cov pol B r A D a b x h z E P f e C _ _ _ _ p hi hf yes
        (Pieces.ordered ((N).fee z) (Job.legs N h z) _ _ hp) (rest _ _ _ _ p hi)) _

end GI.LogSquared.Wide.Wire.LinearPlay
end
