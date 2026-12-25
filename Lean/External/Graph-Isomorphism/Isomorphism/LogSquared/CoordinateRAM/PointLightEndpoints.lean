module

public import Isomorphism.LogSquared.CoordinateRAM.PointLightMotion
public import Isomorphism.LogSquared.CoordinateRAM.PointSpanCalls

@[expose] public section

/-! # Fix the order of the prefix move and the inverse alignment at the two endpoints -/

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

open GI.RAM.ShortRead GI.Position.Equalizer GI.Position.WreathAction EqualizerRAM
variable {q : α → LightCall}

open GI.FiniteAlgebra.ExtensionRows PointBoard.Correction
attribute [local instance] ground small fullTower smallTower

abbrev shift := c.hit.start.m.val * c.l.spanMove
abbrev back := ((Reached.space c.u).move c.shift 1).symm

theorem source_eq :
    (c.node.x : c.U).val = (Reached.space c.u).action.act c.i.2.val c.u.left := by
  let E := GI.LogSquared.Positions.Mixed.Chart.ones c.a.D (Reached.space c.u) c.u.left
  have e := (E c.l.k.val).lift_apply c.i.2
    (GI.LogSquared.Positions.Mixed.Chart.source c.a.D (Reached.space c.u) c.u.left c.l.k.val)
  exact e.trans (DFunLike.congr_fun ((Reached.space c.u).move_basic c.i.2.val) c.u.left)

theorem target_eq : (c.node.y : c.U).val = c.back c.u.right := by
  apply (((Reached.space c.u).move c.shift 1).eq_symm_apply).mpr
  change (Reached.space c.u).move
    (c.hit.start.m.val * (c.a.embedFixed c.l.q.rep * c.l.t.val)) 1 _ = _
  rw [← mul_assoc]
  exact alignedTarget_apply c.hit.start.carries
    (GI.LogSquared.Positions.Mixed.Chart.target c.a.D (Reached.space c.u) c.u.right c.l.t.val c.l.j)

namespace Physical
variable (h : Physical Γ q)
include h

theorem source (m : Scan.Table Γ (fun i => (q i).a.fullAction (q i).i.2.val)) :
    Word Γ (fun i => (q i).root.row (q i).node.x) := by
  apply h.contract
  exact (h.move _ m _ h.left).congr fun i => congrArg (q i).vector (q i).source_eq.symm

theorem target (p : Scan.Table Γ (fun i => (q i).a.fullAction (q i).hit.start.m.val)) :
    Word Γ (fun i => (q i).root.row (q i).node.y) := by
  have t := h.reached.offset h.board.tests.toLengths (fun i => (q i).hit.start.m) p
  have v := forward (fun i => (q i).s) h.actions h.arithmetic (fun i => (q i).shift) t
  have b := Nonunit.basis_rows (fun i => tower (q i).s.field (q i).s.basis)
    h.field.prime (h.dim.mul h.field.size)
  apply h.contract
  apply (GI.RAM.Quartic.Operators.inverse (fun i => (q i).frame) (fun i => (q i).frame)
    (fun i => ((Reached.space (q i).u).move (q i).shift 1).restrictScalars (q i).Z)
    (fun i => (q i).u.right) h.field.prime h.ambientWidth h.ambientWidth b v h.right).congr
  intro i
  exact congrArg (q i).vector (q i).target_eq.symm

end Physical
end LightCall

end StackRead

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
