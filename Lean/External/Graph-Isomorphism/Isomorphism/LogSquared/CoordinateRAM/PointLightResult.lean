module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightRoot

@[expose] public section

/-! # Identify the stored reply after removing the position prefix -/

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

open GI.RAM.ShortRead

abbrev solution :=
  (Vector.initial c.node c.root.s c.root.hd c.root.hg c.root.hD c.root.hp c.root.ht
    c.root.limit).execute c.s.field
    (SpanField.extend c.s.field (GI.SingleExponential.installedSolver c.a.p))
    (Operations.ofFieldBasis.{0} c.a.D.lifted.Point c.s.field)

abbrev result := Solvable.reply c.hit.deck.right (c.hit.light c.i)

theorem output : c.root.output GI.SingleExponential.installedSolver =
    Pullback.reply c.root.act c.solution.answer := rfl

theorem tail_eq : c.root.tail = c.cut.keptAct := by
  apply MonoidHom.ext
  intro g
  apply Equiv.Perm.ext
  intro j
  change c.a.ordered.symm (c.a.D.lifted.mixedAction.act (c.a.ordered j)
    (c.a.D.lifted.included c.cut.field g⁻¹)) =
    c.a.ordered.symm (c.a.D.lifted.mixedAction.act (c.a.ordered j)
      (c.a.D.lifted.included c.cut.field g)⁻¹)
  exact congrArg (fun a => c.a.ordered.symm (c.a.D.lifted.mixedAction.act (c.a.ordered j) a))
    (map_inv (c.a.D.lifted.included c.cut.field) g)

theorem suffix : c.root.tail.comp c.node.η = c.l.outsideAct :=
  (congrArg (fun f => f.comp c.node.η) c.tail_eq).trans c.cut.compatible

theorem relabel (o : Option (GeneratorCoset c.node.L)) :
    Pullback.reply (c.root.tail.comp c.node.η) o = Solvable.reply c.l.outsideAct o := by
  rw [c.suffix]
  cases o <;> rfl

set_option maxHeartbeats 1100000 in
theorem stored : Pullback.reply (c.root.tail.comp c.node.η) c.solution.answer = c.result :=
  (c.relabel _).trans (c.s.ticket c.l c.hit c.i c.hi).symm

end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
