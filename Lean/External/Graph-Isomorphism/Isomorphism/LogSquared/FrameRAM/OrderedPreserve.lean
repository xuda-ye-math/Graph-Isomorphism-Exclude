module

public import Isomorphism.LogSquared.FrameRAM.OrderedApply

@[expose] public section

/-! # Compute the preserving coefficients by elimination over the original field -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.RAM.Auxiliary.SingleExponential GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.FiniteAlgebra.ExtensionRows MulOpposite
open GI.LogSquared.Wide.Wire.CoordinatePlay
open PointBoard.Correction
attribute [local instance] coeffAlg coeffTower oppTower
open scoped _root_.Classical

namespace Sheet
attribute [local instance] subModule subTower slotModule slotTower
namespace Read
variable {b : α → Sheet} (h : Read Γ b)
include h

theorem algebraAxes : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (ExtensionRows.tower (b i).node.B.field (b i).node.B.coeff)).tests
    ((List.finRange (b i).node.B.m).map (b i).node.B.coeff)) := by
  let m := fun i => (b i).node.B.m
  let n := fun i => (List.finRange (m i)).length
  have hm : Num Γ n := h.data.m.congr fun _ => List.length_finRange.symm
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Elimination.map_rows (p := fun i => (b i).node.p) (V := fun i => (b i).node.C)
    (cs := fun i => (Coordinates.fromBasis (ExtensionRows.tower (b i).node.B.field (b i).node.B.coeff)).tests) (l := fun i => List.finRange (m i))
    (fun i => ⇑(b i).node.B.coeff) hm
  apply TowerReduction.axis (b := fun z => (b z.1).node.B.field) (fun z => (b z.1).node.B.coeff)
    (h.data.field.weaken inc) (h.data.m.liftFin n)
  apply (Num.finIndex Γ n).congr
  intro z
  rw [List.get_eq_getElem,List.getElem_finRange]
  rfl

omit h in
private theorem preserved_eq (t : Sheet) :
    BlockRun.retained t.checks ((List.finRange t.node.B.m).map t.node.B.coeff) = t.preserved := by
  unfold BlockRun.retained BlockRun.tests Sheet.preserved preservingRows Sheet.checks
  rfl

theorem checkSize : Num Γ (fun i => (b i).checks.length) :=
    (h.k.mul h.data.n).congr fun i =>
      (preservationTests_length (C := (b i).node.C) (b i).node.B.space (b i).rs).symm

set_option maxHeartbeats 350000 in
theorem preservingWord : Word Γ (fun i => Elimination.rows
    (Coordinates.fromBasis (ExtensionRows.tower (b i).node.B.field (b i).node.B.coeff)).tests (b i).preserved) := by
  refine LightRAM.LinearTests.finish (Γ := Γ) (p := fun i => (b i).node.p) (K := fun i => (b i).node.F)
    (n := fun i => (b i).node.B.m) (k := fun i => (b i).node.B.e)
    (V := fun i => (b i).node.C) (b := fun i => (b i).node.B.field)
    (fun i => (b i).node.B.coeff) h.data.field h.data.m
    (fun i => (b i).checks) h.checkSize ?_ (fun i => (List.finRange (b i).node.B.m).map (b i).node.B.coeff)
    (fun i => (b i).preserved) (fun i => preserved_eq (b i)) h.algebraAxes
  intro β Δ e inc j hj γ Θ f nxt u hu
  exact h.family inc j hj nxt u hu

theorem preserved : Archive.Visible Γ (fun i => (b i).node.scalarRow) (fun i => (b i).preserved) := by
  let l := fun i => (b i).preserved
  let c := fun i => (Coordinates.fromBasis (ExtensionRows.tower (b i).node.B.field (b i).node.B.coeff)).tests
  have n := Nonunit.basis_width (fun i => (b i).node.scalarBasis)
    (h.data.m.mul h.data.field.size)
  exact Archive.visible (Elimination.count (cs := c) (xs := l) h.preservingWord)
    (Elimination.all_rows (cs := c) (xs := l) n h.preservingWord)

theorem lifted : Archive.Visible Γ (fun i c => (b i).node.scalarRow c.val)
    (fun i => (b i).lifted) := by
  apply Archive.Records.congr h.preserved
  intro i
  dsimp only
  rw [← internalRows_val (b i).preserved (b i).preserved_span,List.map_map]
  rfl

end Read


end Sheet

end Node

end GI.LogSquared.FrameRAM
end
