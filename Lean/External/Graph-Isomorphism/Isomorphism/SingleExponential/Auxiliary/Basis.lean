module

public import Isomorphism.SingleExponential.Auxiliary.Saturation
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Mixed.Child.Job

@[expose] public section

/-!
# Computing the registered basis from the row generators

The saturation only uses positive and negative Schreier generators.
Uniqueness of the reduced basis identifies the computed child with
the one indexed by the original semantic question.
-/

noncomputable section

namespace GI.RAM.Auxiliary.SingleExponential.Mixed

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed Prime Cut
open GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches.Context.Corrections

namespace Win

variable (w : Win)

abbrev issue (q : w.b.taskType) : w.b.x.N.Vector w.b.roll w.b.i :=
  w.b.E.issue w.b.trimMap w.b.source w.target rfl
    (w.b.family.commutes w.b.I (w.b.roll.atRow_mem w.b.i)) q

theorem valid (q : w.b.taskType) : w.b.x.N.Valid w.b.roll w.b.i (w.issue q) :=
  smaller_local w.b.roll w.b.x.N.D w.b.x.N.hc w.b.x.N.x w.b.i _ rfl

variable (r : w.b.rowType)

abbrev signed := signs (w.residual r)
abbrev seed := w.b.E.seeds (w.residual r) w.b.induced
abbrev terms := w.b.E.saturated (w.residual r) w.b.induced w.b.cols
abbrev retainedRows := canonicalBasisRows (w.terms r) w.b.slotBasis

theorem span : rowSpan (ZMod w.b.x.B.p) (w.terms r) =
    (w.b.E.testAlgebra (GI.Position.BudgetTest.effective w.b.testMap r)).toSubmodule := by
  let : FiniteDimensional (ZMod w.b.x.B.p)
      (RowEnd (ZMod w.b.x.B.p) (w.b.x.N.D.orbitSpan (w.b.x.N.A.complement w.b.I) w.b.x.N.x)) :=
    Module.Finite.of_basis w.b.slotBasis
  have he := w.b.E.saturated_span (w.residual r) w.b.induced
    (inducedRows_span w.b.x.N.a w.b.x.b w.b.rs w.b.spans) w.b.cols
  exact he.trans (congrArg (fun l => (w.b.E.testAlgebra l).toSubmodule) (w.presented r))

def coeffBasis :=
  explicitBasis w.b.slotBasis _ (w.terms r) (w.span r)

theorem coeffAt (j : Fin (w.coeffBasis r).1) :
    ((w.coeffBasis r).2 j).val = (w.retainedRows r).get j :=
  rowsBasis_apply (w.retainedRows r)
    ((canonical_correct (w.terms r) w.b.slotBasis).2.1.trans (w.span r))
    (canonical_correct (w.terms r) w.b.slotBasis).2.2 j

theorem standard (q : w.b.taskType) :
    w.coeffBasis q.1 = w.b.x.N.canonical w.b.roll w.b.i (w.issue q) :=
  explicitBasis_eq w.b.slotBasis _ _ _

end Win

variable {α : Type} {Γ : Formula.Context α} {w : α → Win}

namespace Ready

variable (h : Ready Γ w) (r : ∀ i, (w i).b.rowType)
    (hr : Word Γ (fun i => (w i).b.rowWord (r i))) (ok : ∀ i, r i ∈ (w i).b.rowList)
include h hr ok

theorem signed : PermList Γ (fun i => ((w i).signed (r i)).map (w i).b.perm) := by
  have hs := Rows.residual h r hr ok
  apply Word.congr (hs.letters h.surface.visible.total)
  intro i
  simp only [Win.signed,signs,Sift.letters,List.map_append,List.map_map,Function.comp_def,map_inv]

theorem seeds : Word Γ (fun i => Elimination.rows (w i).b.cols.tests ((w i).seed (r i))) := by
  let l := fun i => (w i).signed (r i)
  let n := fun i => (l i).length
  have hs := signed h r hr ok
  have t := Atom.Probe.entries (l := l) (f := fun i => (w i).b.perm) hs h.surface.visible.total
  have k := Atom.Probe.count (l := l) (f := fun i => (w i).b.perm) hs
  have a := (h.surface.liftFin n).motion (fun z => (l z.1).get z.2) t
  have y := Elimination.map_rows (p := fun i => (w i).b.x.B.p)
    (V := fun i => RowEnd (ZMod (w i).b.x.B.p) (w i).b.U)
    (cs := fun i => (w i).b.cols.tests) (l := l) (fun i => (w i).b.motion) k a
  exact Elimination.append_rows
    (Cut.Surface.writeRows (b := fun i => (w i).b) (fun i => (w i).b.induced)
      h.surface.induced) y

theorem terms : Word Γ (fun i => Elimination.rows (w i).b.cols.tests ((w i).terms (r i))) :=
  h.surface.saturate (fun i => (w i).seed (r i)) (seeds h r hr ok)

theorem canonical : Word Γ (fun i => Elimination.rows (w i).b.cols.tests
    ((w i).retainedRows (r i))) :=
  Standard.canonical (fun i => (w i).b.slotBasis) h.surface.visible.seen.prime
    (h.surface.k.mul h.surface.k) (fun i => (w i).terms (r i)) (terms h r hr ok)

end Ready
end GI.RAM.Auxiliary.SingleExponential.Mixed
