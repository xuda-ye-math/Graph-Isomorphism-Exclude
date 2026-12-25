module

public import Isomorphism.LogSquared.LightRAM.RowSeed

@[expose] public section

/-! # Bind each retained vector request to its canonical child -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite
open GI.Position.Batches.Context.Corrections

attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

attribute [local instance] RowCut.subModule RowCut.subTower
attribute [local instance] RowCut.slotModule RowCut.slotTower
open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α : Type} {Γ : Formula.Context α} {u : α → Win}


namespace Win

variable (u : Win) (q : u.b.taskType)

def child : Job :=
  u.b.x.below u.b.i (u.issue q) (u.valid q) (u.coeffBasis q.1)

theorem lower : u.b.x.lower u.b.i (u.issue q) = some (u.child q) :=
  u.b.x.lower_eq _ _ (u.valid q) _ (u.standard q)

theorem coefficient_eq (r : Fin (u.child q).N.m) (s : Fin (u.child q).N.n) :
    (u.child q).coefficient r s =
      ((u.retainedRows q.1).get r).unop (u.b.subBasis s) :=
  congrArg (fun z : RowEnd u.b.x.B.F u.b.U => unop z (u.b.subBasis s)) (u.coeffAt q.1 r)

theorem encoded (v : u.b.U) : (u.child q).vector v = u.b.row v :=
  (u.child q).vector_eq _

end Win

structure Choices : Prop where
  selected : ∀ b : RowCut, b.Selected
  aligned : ∀ w : Win, w.b.x.N.D.primeCorrection w.b.x.B.e w.b.x.N.a w.b.x.N.b
    w.b.rs (w.b.ts w.z.j) w.offset = some w.unit

namespace Ready

variable (h : Ready aux Γ u) (hc : Choices)
include h hc

theorem target : Word Γ (fun i => (u i).b.x.vector (u i).target.val) := by
  have a := h.surface.visible.readUnit _ _ h.display.source h.display.target
    (fun i => (u i).offset) (translation h) (fun i => (u i).unit) (fun i => hc.aligned (u i))
  exact h.surface.visible.alignedTarget _ _ (translation h) a
    (fun i => (u i).target.val) (fun i => (u i).moves)

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
