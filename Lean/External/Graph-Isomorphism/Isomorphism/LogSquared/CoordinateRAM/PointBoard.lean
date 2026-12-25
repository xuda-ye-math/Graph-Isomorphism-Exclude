module

public import Isomorphism.LogSquared.CoordinateRAM.PointPerm
public import GIReduce.LogSquared.Coordinates.Atlas

@[expose] public section

/-! # Numbered chart actions on the actual list of projected points -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.RAM.First.Quartic.Inflation.Affine.Mixed

structure PointBoard where
  G : Type
  X : Type
  I : Type
  [grp : Group G]
  [finiteX : Fintype X]
  [decX : DecidableEq X]
  [decG : DecidableEq G]
  [decI : DecidableEq I]
  A : Layout G X I
  w : I → ℕ
  u : ℕ
  p : ℕ
  D : Atlas A w u p
  s : List A.ambient

namespace PointBoard
attribute [instance] grp finiteX decX decG decI
variable (a : PointBoard)

abbrev positions := a.D.positionOrder.positions
abbrev locals := ChartNumber.localRows a.A a.D.chart
abbrev points := a.A.points a.positions a.locals
abbrev degree := a.points.dedup.length
abbrev perm := ChartNumber.perm a.A a.D.chart a.D.positionOrder
abbrev moves := a.s.map a.perm
abbrev turn (g : a.A.ambient) (x : a.A.Point) := a.A.mixedAction.act x g

theorem inverse (g : a.A.ambient) (j : Fin a.degree) :
    a.turn g (a.points.dedup.get j) = a.points.dedup.get ((a.perm g)⁻¹ j) := by
  let e := ChartNumber.number a.A a.D.chart a.D.positionOrder
  rw [← map_inv]
  change _ = e.symm (e (a.A.mixedAction.toPerm g⁻¹ (e.symm j)))
  rw [Equiv.symm_apply_apply,map_inv,RightAction.inv_toPerm_apply]
  rfl

theorem relates (x y : a.A.Point) (g : a.A.ambient) :
    a.turn g x = y ↔
      g.val.outer⁻¹ x.val.1 = y.val.1 ∧ x.val.2 * g.val.base x.val.1 = y.val.2 := by
  exact a.A.embed_injective.eq_iff.symm.trans Prod.ext_iff

end PointBoard

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
