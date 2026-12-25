module

public import Isomorphism.LogSquared.TowerRAM.Setup

@[expose] public section

/-! # The top action of the actual projected equation -/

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


structure Upper (t : Setup) where
  g : Internal t.d
  H : Frame g
  en : t.y.frame.Entry H
  ht : H.Exact
  hg : g.measure ≤ Track.Cost.extent t.j t.e ^ 10
  q : Item H t.hd
  req : Equations.Request q 0
  only : q.task.topOnly H

namespace Upper
variable {t : Setup} (u : Upper t)

abbrev Z := u.req.through u.ht u.only
abbrev T := Equations.numbering u.req u.ht u.only
abbrev n := (u.g.single t.hd).measure
abbrev simple := u.Z.simple u.q.task.leaf.simple
theorem positive : 0 < u.Z.frame.dimension := u.q.task.leaf.positive
theorem small : u.n ≤ Track.Cost.extent t.j t.e ^ 130 :=
  VectorRoute.single (hd := t.hd) u.hg

theorem top : Nat.clog 2 (Nat.card u.Z.frame.G) ≤ t.y.frame.topLog :=
  (u.q.task.top_size u.H u.ht).trans u.en.top

def view : Affine.Descent.View u.Z.frame u.T.action where
  e := Equiv.refl _
  points := List.map_id _
  action := by
    intro g y
    change ((RightAction.ofPerm (u.q.task.top u.H).range.subtype).toPerm g) y = g.val y
    rw [RightAction.toPerm_ofPerm]
    rfl

end Upper

end GI.LogSquared.Wide.Wire.TowerPlay
end
