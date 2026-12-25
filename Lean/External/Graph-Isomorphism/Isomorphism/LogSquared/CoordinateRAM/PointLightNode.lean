module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightCall

@[expose] public section

/-! # Use the actual light node and its native coefficient maps -/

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

variable (c : LightCall)
abbrev dec : DecidableEq c.u.F := c.s.decidable
abbrev finite : Finite c.u.F := c.s.finite
abbrev prime : Fact c.a.p.Prime := c.s.prime
abbrev algebra : Algebra (ZMod c.a.p) c.u.F := c.s.algebra

attribute [local instance] dec finite prime algebra upper_finite

abbrev node := lightNode c.a.D c.d.layout c.a.s c.a.embedFixed c.l.k (c.a.D.context c.u.model)
    c.u.left c.u.right (GI.LogSquared.Positions.Mixed.Chart.ones c.a.D
      (c.a.D.context c.u.model) c.u.left) c.l.t.val c.l.j c.l.q c.hit.start
    (c.a.D.pulled c.u.model).disjoint c.hit.gens c.hit.top c.i
    c.s.basis c.cut.s c.cut.generated c.hi

theorem faithful : Function.Injective
    (GI.Position.Batches.Context.coeffAction c.u.F c.node.C c.node.V) := by
  intro x y h
  apply MulOpposite.unop_injective
  apply Subtype.ext
  apply MulOpposite.unop_injective
  apply LinearMap.ext
  intro v
  exact DFunLike.congr_fun h v

theorem degree : c.node.degree ≤ c.a.u :=
  (light_good c.a.D c.d.layout c.a.s c.a.embedFixed c.l.k (c.a.D.context c.u.model)
    c.u.left c.u.right (GI.LogSquared.Positions.Mixed.Chart.ones c.a.D
      (c.a.D.context c.u.model) c.u.left) c.l.t.val c.l.j c.l.q c.hit.start
    (c.a.D.pulled c.u.model).disjoint c.hit.gens c.hit.top c.i c.hi
    c.s.basis c.cut.s c.cut.generated).degree

theorem bound : GI.Position.Batches.Mixed.Vector.omegaWeight c.node ≤
    2 * (LinearLayout.mass c.a.A c.a.w + c.a.u) :=
  weight_le c.a.D c.d.layout c.a.s c.a.embedFixed c.l.k (c.a.D.context c.u.model)
    c.u.left c.u.right (GI.LogSquared.Positions.Mixed.Chart.ones c.a.D
      (c.a.D.context c.u.model) c.u.left) c.l.t.val c.l.j c.l.q c.hit.start
    (c.a.D.pulled c.u.model).disjoint c.hit.gens c.hit.top c.i c.hi
    c.s.basis c.cut.s c.cut.generated

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
