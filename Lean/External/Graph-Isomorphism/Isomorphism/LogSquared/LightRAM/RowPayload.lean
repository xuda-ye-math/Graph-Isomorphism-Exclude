module

public import Isomorphism.LogSquared.LightRAM.RowChild

@[expose] public section

/-! # Read the source, target and retained endomorphism columns in child coordinates -/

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


namespace Ready

variable (h : Ready aux Γ u) (hc : Choices) (q : ∀ i, (u i).b.taskType)
    (hq : Word Γ (fun i => (u i).b.taskWord (q i)))
    (ok : ∀ i, q i ∈ (u i).taskList)
include h hc hq ok

theorem coeffRows : Word Γ (fun i => Elimination.rows (u i).b.cols.tests
    ((u i).retainedRows (q i).1)) :=
  canonical h (fun i => (q i).1) (LightRAM.Budget.read hq).1
    (fun i => (u i).row_mem _ (ok i)) (fun i => hc.selected (u i).b)

theorem dimension : Num Γ (fun i => ((u i).child (q i)).N.m) :=
  Elimination.count (cs := fun i => (u i).b.cols.tests)
    (xs := fun i => (u i).retainedRows (q i).1) (coeffRows h hc q hq ok)

omit ok in
theorem source : Word Γ (fun i => ((u i).child (q i)).vector ((u i).child (q i)).N.x) := by
  have a := h.surface.motion (fun i => hc.selected (u i).b) (fun i => (q i).2)
    (LightRAM.Budget.read hq).2
  have s := h.surface.contract (fun i => (u i).b.source) h.surface.visible.data.source
  exact (h.surface.eval _ a _ s).congr fun i => ((u i).encoded (q i) _).symm

omit ok hq in
theorem aligned : Word Γ (fun i => ((u i).child (q i)).vector ((u i).child (q i)).N.y) :=
  (h.surface.contract (fun i => (u i).target) (target h hc)).congr fun i =>
    ((u i).encoded (q i) _).symm

theorem coeffAt (r : ∀ i, Fin ((u i).child (q i)).N.m)
    (s : ∀ i, Fin ((u i).child (q i)).N.n)
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => ((u i).child (q i)).vector (((u i).child (q i)).coefficient (r i) (s i))) := by
  have w := Elimination.row_at (cs := fun i => (u i).b.cols.tests)
    (xs := fun i => (u i).retainedRows (q i).1) (i := r) h.surface.columns (coeffRows h hc q hq ok) hr
  have a := h.surface.eval (fun i => ((u i).retainedRows (q i).1).get (r i)) w
    (fun i => (u i).b.subBasis (s i)) (h.surface.axis s hs)
  exact a.congr fun i => ((u i).encoded (q i) _).symm.trans
    (congrArg ((u i).child (q i)).vector ((u i).coefficient_eq (q i) (r i) (s i)).symm)

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
