module

public import Isomorphism.SingleExponential.Auxiliary.Child

@[expose] public section

/-!
# Sending canonical child packets

Only the rows occurring in the actual ordered job list are evaluated.
Their admissibility supplies the index bound used during saturation.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed.Ready

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.RAM.Quartic GI.FiniteAlgebra Module MulOpposite

variable {α : Type} {Γ : Formula.Context α} {u : α → Win}

section


variable (h : Ready Γ u)
include h
variable (q : ∀ i, (u i).b.taskType)
    (hq : Word Γ (fun i => (u i).b.taskWord (q i)))
    (ok : ∀ i, q i ∈ (u i).taskList)
include hq ok

theorem coeffRows : Word Γ (fun i => Elimination.rows (u i).b.cols.tests
    ((u i).retainedRows (q i).1)) :=
  Ready.canonical h (fun i => (q i).1) (Cut.Budget.read hq).1 (fun i => (u i).row_mem _ (ok i))

theorem dimension : Num Γ (fun i => ((u i).child (q i)).N.m) :=
  Elimination.count (cs := fun i => (u i).b.cols.tests)
    (xs := fun i => (u i).retainedRows (q i).1) (coeffRows h q hq ok)

omit ok in
theorem source : Word Γ (fun i => ((u i).child (q i)).row ((u i).child (q i)).N.x) :=
  h.surface.contract (fun i => ((u i).b.motion (q i).2).unop (u i).b.source)
    (h.surface.liftAt (fun i => (q i).2) (Cut.Budget.read hq).2
      (fun i => (u i).b.source) h.surface.visible.seen.source)

omit ok hq in
theorem aligned : Word Γ (fun i => ((u i).child (q i)).row ((u i).child (q i)).N.y) :=
  h.surface.contract (fun i => (u i).target) (Ready.target h)

theorem coeffAt (r : ∀ i, Fin ((u i).child (q i)).N.m)
    (s : ∀ i, Fin ((u i).child (q i)).N.n)
    (hr : Num Γ (fun i => (r i).val)) (hs : Num Γ (fun i => (s i).val)) :
    Word Γ (fun i => ((u i).child (q i)).row (((u i).child (q i)).coefficient (r i) (s i))) := by
  have n := Nonunit.basis_width (fun i => (u i).b.slotBasis) (h.surface.k.mul h.surface.k)
  have w := Elimination.row_at (cs := fun i => (u i).b.cols.tests)
    (xs := fun i => (u i).retainedRows (q i).1) (i := r) n (coeffRows h q hq ok) hr
  have a := h.surface.eval (fun i => ((u i).retainedRows (q i).1).get (r i)) w
    (fun i => (u i).b.subBasis (s i)) (h.surface.atBasis s hs)
  exact a.congr fun i => congrArg ((u i).child (q i)).row
    ((u i).coefficient_eq (q i) (r i) (s i)).symm


end

section


variable (h : Ready Γ u)
include h

theorem display (q : ∀ i, (u i).b.taskType) :
    Cover.Feed Γ (fun i => ((u i).child (q i)).a) := by
  have e := h.surface.visible.child (fun i => (u i).b.i) h.surface.shown
  obtain ⟨B,hB,hb⟩ := e.budget
  refine ⟨e.count,e.degree,?_,h.surface.visible.display.parameter,h.surface.actual,
    fun i => (u i).childGood (q i) (h.surface.visible.display.good i)⟩
  exact Principal.Grade.power (Num.const _ 2) e.count hB (fun _ => by decide) hb

variable (q : ∀ i, (u i).b.taskType)
    (hq : Word Γ (fun i => (u i).b.taskWord (q i)))
    (ok : ∀ i, q i ∈ (u i).taskList)
include hq ok

set_option maxHeartbeats 550000 in
theorem generators : Mail.Generators Γ (fun i => (u i).child (q i)) where
  prime := h.surface.visible.seen.prime
  n := h.surface.k
  m := Ready.dimension (u := u) h q hq ok
  source := Ready.source (u := u) h q hq
  target := Ready.aligned (u := u) h q
  coeffAt e k he r s hr hs :=
    Ready.coeffAt (u := u ∘ e) (h.pull e k he) (fun i => q (e i))
      (hq.pull e k he) (fun i => ok (e i)) r s hr hs
  actions := Ready.actions (u := u) h q

set_option maxHeartbeats 500000 in
theorem send : Word Γ (fun i => Mail.packet ((u i).child (q i))) := by
  have colors := h.surface.visible.colors.below (fun i => (u i).b.i)
    (fun i => (u i).issue (q i)) (fun i => (u i).valid (q i))
    (fun i => (u i).coeffBasis (q i).1) h.surface.shown
  exact Mail.packet_of_generators (generators h q hq ok) (display h q)
    (h.surface.visible.child (fun i => (u i).b.i) h.surface.shown) h.surface.ambient colors


end

end GI.RAM.Auxiliary.SingleExponential.Mixed.Ready
