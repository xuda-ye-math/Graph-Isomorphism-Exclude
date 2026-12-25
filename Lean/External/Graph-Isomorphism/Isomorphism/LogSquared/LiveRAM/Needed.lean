module

public import Isomorphism.LogSquared.LiveRAM.Combine

@[expose] public section

/-! # From live local programs to all ordinary residual legs -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.LivePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Tasks GI.LogSquared.Feedback
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.LogSquared.Affine.Raw (Item)
open GI.Vector.Affine (Principal)
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.LogSquared.CoreRAM GI.Faithful.Ordinary.Frame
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
local notation "legsAt" => Legs main cov pol B r A D a b x h z E P f e extra C
local notation "nextAt" => bothAt main cov pol B r A D a b x h z

def Frames : Prop :=
  ∀ {v : Internal x.d} (F : Frame v) (en : Mixed.Source z.frame F) (he : F.Exact)
    (small : v.measure ≤ Cost.extent x.j depth ^ 10) (p : Item F x.hd)
    (hit : Inside (childInput (x := x) F he) p), legsAt F en he small p hit

theorem needed (live : Frames main cov pol B r A D a b x h z E P f e extra C) :
    Needed N h E P f e z extra (continuation main cov pol B r A D a b x h z) C.result := by
  rw [exact_program]
  constructor
  · intro p hp hl t _
    have hi := original N h P f e z p hp
    exact combined main cov pol B r A D a b x h z E P f e extra C z.frame
      (Mixed.Source.direct _) z.exact (Equations.regular main z) p hi
      (live _ _ _ _ p hi) _
  · intro v p hp hl t _
    have hi := doubled N h P f e z v p hp
    exact combined main cov pol B r A D a b x h z E P f e extra C (z.frame.originalFrame v)
      (Mixed.Source.copy _ v) (z.frame.original_top z.exact v) (Equations.copied main z v) p hi
      (live _ _ _ _ p hi) _

end GI.LogSquared.Wide.Wire.LivePlay
end
