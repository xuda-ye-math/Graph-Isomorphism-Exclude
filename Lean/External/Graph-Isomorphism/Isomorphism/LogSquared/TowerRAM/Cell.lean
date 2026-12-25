module

public import Isomorphism.LogSquared.TowerRAM.Setup

@[expose] public section

/-! # The local action of a single marked orbit -/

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


structure Cell (t : Setup) where
  p : ℕ
  [prime : Fact p.Prime]
  s : ℕ
  n : ℕ
  M : GI.Vector.Affine.Frame.{0,0,0} p (Fin s) t.d
  x : GI.Vector.Affine.Job M
  T : Numbered t.d s M.G
  gens : T.gens = M.gens
  view : Affine.Descent.View M T.action
  bounds : M.Bounds n
  small : n ≤ Track.Cost.extent t.j t.e ^ 130
  width : s ≤ Early.letters t.R
  origin : Chief.FromCover M n
  simple : M.action.Simple
  positive : 0 < M.dimension

attribute [instance] Cell.prime

namespace Cell
variable {t : Setup} (u : Cell t)

theorem degree : Fintype.card (Fin u.s) ≤ Early.letters t.R :=
  (Fintype.card_fin u.s).le.trans u.width

abbrev leaf (t : Setup) : OrbitCell.Leaf t.y t.port.c t.w t.u
    (Track.Cost.workFee t.j (Top.cost t.e t.r t.w t.b))
    (Track.Cost.limit t.j (Hierarchy.exponent t.r t.w 0)) :=
  Top.localLeaf t.main t.y t.A t.C t.hw t.hu t.fee t.r t.he t.hf t.hr t.hd t.cov t.pol

abbrev pairs :=
  OrbitCell.linear (N := u.M) t.main t.y t.A t.C t.hw t.hu t.fee t.r t.he t.hf t.weak t.hd
    (leaf t) u.T.classBound u.bounds u.small u.degree u.origin u.simple u.positive

end Cell

end GI.LogSquared.Wide.Wire.TowerPlay
end
