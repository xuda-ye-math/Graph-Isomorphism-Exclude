module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightNode

@[expose] public section

/-! # Launch an installed ticket with its original point numbering and charged reserve -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.Quartic GI.FiniteAlgebra GI.Position.Batches Module
open GI.LogSquared.Positions.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
namespace StackRead
open GI.LogSquared.Coordinates GI.Position.Batches.Mixed
open GI.LogSquared.Positions.Mixed.Chart GI.Vector.Coordinates GI.LogSquared.Models
open PointBoard PointBoard.BranchPlan
attribute [local instance] Atlas.rightModule Atlas.rightTower pointType ambientEq productEq
open scoped GI.LogSquared.Positions.Mixed.Stack
namespace LightCall
attribute [local instance] dec finite prime algebra upper_finite
variable (c : LightCall)

def root : LightRAM.Root (lightCap c.a.u) where
  G := c.a.D.Base
  ι := c.a.I
  P := c.a.D.lifted.Point
  F := c.u.F
  p := c.a.p
  k := c.s.e
  e := c.s.field
  b := c.a.points.length
  v := c.a.ordered.symm
  N := c.node
  s := ⟨c.a.u⟩
  hd := c.d.layout.lower
  hg := light_class c.a.D c.d.layout c.a.s c.a.embedFixed c.l.k (c.a.D.context c.u.model)
    c.u.left c.u.right (GI.LogSquared.Positions.Mixed.Chart.ones c.a.D
      (c.a.D.context c.u.model) c.u.left) c.l.t.val c.l.j c.l.q c.hit.start
    (c.a.D.pulled c.u.model).disjoint c.hit.gens c.hit.top c.i c.hi
    c.s.basis c.cut.s c.cut.generated
  hD := c.degree.trans (Nat.le_self_pow (by decide : 10 ≠ 0) _)
  hp := c.degree.trans (lightCap_degree _)
  ht := lightCap_pos _
  limit := Nat.le_mul_of_pos_left _ (by decide)
  hi := c.anchor
  regular := c.regular
  faithful := c.faithful
  ordered := c.ordered

theorem depth : GI.Primitive.height c.root.N.degree < lightCap c.a.u :=
  LightRAM.depth_room c.degree c.d.layout.lower

theorem price : c.root.cost ≤
    LightRAM.price (2 * (LinearLayout.mass c.a.A c.a.w + c.a.u)) c.a.u :=
  Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (Nat.add_le_add_right c.bound _))

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
