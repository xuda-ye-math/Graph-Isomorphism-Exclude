module

public import Isomorphism.LogSquared.TowerRAM.TopRoute

@[expose] public section

/-! # Linking both head matches to the final restriction -/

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

namespace Upper
variable {t : Setup} (u : Upper t)


abbrev L := RouteData.descent u.route u.positive
abbrev image := RouteData.number u.route u.positive

theorem lastTop : Nat.clog 2 (Nat.card u.L.last.child.G) ≤ t.y.frame.topLog :=
  (VectorRoute.order u.L.last).trans u.top

def link : Link u.route where
  hp := u.positive
  origin := Equations.top_source u.req u.ht u.only
  main := t.main
  covers := t.cov
  polar := t.pol
  outer := VectorRoute.tables (N := u.Z.frame) (hd := t.hd) t.main t.y t.A t.C
    t.hw t.hu t.fee t.r t.he t.hf t.weak u.Z.bounded u.small u.top
  outerSplit := (Equations.head (u.Z.frame.available u.Z.bounded) (Early.letters t.R)).split
  inner := Top.serve (N := u.L.last.child) t.main t.y t.A t.C t.hw t.hu t.fee t.r t.he
    t.hf t.hr t.hd (u.L.last.group_bound u.Z.bounded) u.lastTop
  innerSplit := (Equations.head u.image (Early.letters t.R)).split

end Upper

end GI.LogSquared.Wide.Wire.TowerPlay
end
