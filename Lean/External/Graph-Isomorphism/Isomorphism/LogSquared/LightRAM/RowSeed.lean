module

public import Isomorphism.LogSquared.LightRAM.RowBasis

@[expose] public section

/-! # Read the signed generators, saturate and choose the ordered basis -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula First First.Image First.Quartic.Inflation
open First.Quartic.Inflation.Affine.Mixed
open GI.Position.Batches GI.Position.Batches.Mixed
open GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.Position.Batches.Context.Corrections

attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

attribute [local instance] RowCut.subModule RowCut.subTower
attribute [local instance] RowCut.slotModule RowCut.slotTower
open GI.RAM.Auxiliary.SingleExponential
variable {aux : Solver} {α : Type} {Γ : Formula.Context α} {w : α → Win}

namespace View

variable {b : α → RowCut}

theorem writeRows (s : ∀ i, List (RowEnd ((b i).x.B.F) (b i).U))
    (w : Archive.Visible Γ (fun i => (b i).endRow) s) :
    Word Γ (fun i => Elimination.rows (b i).cols.tests (s i)) := by
  have t := Elimination.map_rows (p := fun i => (b i).x.B.p)
    (V := fun i => RowEnd ((b i).x.B.F) (b i).U)
    (cs := fun i => (b i).cols.tests) (l := s) (fun _ => id)
    w.count w.entries
  exact t.congr fun i => congrArg (Elimination.rows (b i).cols.tests) (List.map_id _)

end View

namespace Ready

variable (h : Ready aux Γ w) (r : ∀ i, (w i).b.rowType)
    (hr : Word Γ (fun i => (w i).b.rowWord (r i))) (ok : ∀ i, r i ∈ (w i).b.rowList)
include h hr ok

theorem signed : PermList Γ (fun i => ((w i).signed (r i)).map (w i).b.perm) := by
  have hs := Rows.residual h r hr ok
  apply Word.congr (hs.letters h.surface.visible.total)
  intro i
  simp only [Win.signed,signs,Sift.letters,List.map_append,List.map_map,Function.comp_def,map_inv]

variable (choice : ∀ i, (w i).b.Selected)
include choice

set_option maxHeartbeats 650000 in
theorem seeds : Word Γ (fun i => Elimination.rows (w i).b.cols.tests ((w i).seed (r i))) := by
  let l := fun i => (w i).signed (r i)
  let n := fun i => (l i).length
  have hs := signed h r hr ok
  have t := Atom.Probe.entries (l := l) (f := fun i => (w i).b.perm) hs h.surface.visible.total
  have k := Atom.Probe.count (l := l) (f := fun i => (w i).b.perm) hs
  have a := (h.surface.liftFin n).motion (fun z => choice z.1) (fun z => (l z.1).get z.2) t
  have y := Elimination.map_rows (p := fun i => (w i).b.x.B.p)
    (V := fun i => RowEnd ((w i).b.x.B.F) (w i).b.U)
    (cs := fun i => (w i).b.cols.tests) (l := l) (fun i => (w i).b.motion) k a
  exact Elimination.append_rows
    (View.writeRows (b := fun i => (w i).b) (fun i => (w i).b.induced)
      h.surface.induced) y

theorem terms : Word Γ (fun i => Elimination.rows (w i).b.cols.tests ((w i).terms (r i))) :=
  h.surface.saturate (fun i => (w i).seed (r i)) (seeds h r hr ok choice)

theorem canonical : Word Γ (fun i => Elimination.rows (w i).b.cols.tests
    ((w i).retainedRows (r i))) :=
  AlgebraRound.canonical (fun i => (w i).b.slotBasis) h.surface.visible.field
    (h.surface.k.mul h.surface.k) (fun i => (w i).terms (r i)) (terms h r hr ok choice)

end Ready

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
