module

public import Isomorphism.LogSquared.LinearRAM.Ready

@[expose] public section

/-! # A fixed supplier for both projected affine branches -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.TowerPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Bound GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.RAM.First.Quartic.Inflation GI.LogSquared.Feedback
open GI.LogSquared.Coordinates.Native GI.LogSquared.Wide.Focused
open GI.LogSquared.Affine.Raw (Item)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
open RecoveryPlay
open GI.LogSquared.Positions.Mixed.Chart
open scoped GI.LogSquared.Positions.Mixed.Chart


structure Setup where
  d : ℕ
  hd : 5 ≤ d
  j : Internal d
  R : Frame j
  e : ℕ
  y : Track.Ticket R e
  main : GI.CFSG
  cov : CoverFacts
  pol : PolarFacts
  A : Monomial
  C : Monomial
  r : GI.Tables.Rates
  w : ℕ
  u : ℕ
  b : ℕ
  fee : ℕ
  hw : Early.required e ≤ w
  hu : Early.sources e w ≤ u
  he : max GI.LogSquared.Models.orderPower 32 ≤ w+1
  hf : fee ≤ Track.Cost.workFee j b
  hr : Top.requirement e ≤ w
  f : Inputs R (Early.rules e w A C) w u
  script : Limited R (Early.rules e w A C) w u → Script

namespace Setup
variable (t : Setup)

abbrev space := Early.ready t.R t.A t.C t.hw t.hu
abbrev provider : Focused.TablesAt t.R (Early.rules t.e t.w t.A t.C) t.w t.u
    (Origin.size t.j t.w t.w) (Track.Cost.workFee t.j (Hierarchy.exponent t.r t.w t.b))
    (Track.Cost.limit t.j (Hierarchy.exponent t.r t.w 0)) := Hierarchy.atOrigin t.fee t.main t.he t.r t.hd t.hf
abbrev weak := (Top.weaker t.e).trans t.hr

def port : Sweep.Port where
  d := t.d
  j := t.j
  F := t.R
  c := Early.rules t.e t.w t.A t.C
  w := t.w
  u := t.u
  N := Origin.size t.j t.w t.w
  work := Track.Cost.workFee t.j (Hierarchy.exponent t.r t.w t.b)
  calls := Track.Cost.limit t.j (Hierarchy.exponent t.r t.w 0)
  tables := t.provider
  f := t.f
  script := t.script

end Setup

end GI.LogSquared.Wide.Wire.TowerPlay
end
