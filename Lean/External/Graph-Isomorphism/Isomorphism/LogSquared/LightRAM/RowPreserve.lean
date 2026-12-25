module

public import Isomorphism.LogSquared.LightRAM.RowApply
public import Isomorphism.LogSquared.LightRAM.LinearFinish

@[expose] public section

/-! # Compute the ordered spanning list of preserving coefficients -/

noncomputable section
set_option autoImplicit false
namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM

open Formula Image GI.Position.Batches.Mixed GI.Selection GI.Primitive
open GI.Position.Equalizer GI.Tables Mixed.Cover GI.RAM.ShortRead

open GI.RAM.Auxiliary.SingleExponential GI.LogSquared.Positions.Mixed MulOpposite
open GI.RAM.Quartic
variable {α β : Type} {Γ : Context α} {Δ : Context β} {x r : α → Job} {aux : Solver}

open GI.FiniteAlgebra GI.FiniteAlgebra.ExtensionRows Module
open GI.LogSquared.Wide.Wire.CoordinatePlay

open PointBoard.Correction
attribute [local instance] Job.baseModule Job.baseTower

open GI.Position.Batches
attribute [local instance] Job.primeAlg Job.primeTower Job.rightTower

attribute [local instance] RowCut.subModule RowCut.subTower
attribute [local instance] RowCut.slotModule RowCut.slotTower
namespace View
variable {b : α → RowCut} (h : View aux Γ b)
include h

theorem algebraAxes : Word Γ (fun i => Elimination.rows (Coordinates.fromBasis (tower (b i).x.B.e (b i).x.N.a)).tests
    ((List.finRange (b i).x.N.m).map (b i).x.N.a)) := by
  let m := fun i => (b i).x.N.m
  let n := fun i => (List.finRange (m i)).length
  have hm : Num Γ n := h.visible.data.m.congr fun _ => List.length_finRange.symm
  have inc : Inclusion Γ (Γ.bindFin n) Sigma.fst := ⟨some,fun _ _ => rfl⟩
  apply Elimination.map_rows (p := fun i => (b i).x.B.p) (V := fun i => (b i).x.N.C)
    (cs := fun i => (Coordinates.fromBasis (tower (b i).x.B.e (b i).x.N.a)).tests) (l := fun i => List.finRange (m i))
    (fun i => ⇑(b i).x.N.a) hm
  apply TowerReduction.axis (b := fun z => (b z.1).x.B.e) (fun z => (b z.1).x.N.a)
    (h.visible.field.weaken inc) (h.visible.data.m.liftFin n)
  apply (Num.finIndex Γ n).congr
  intro z
  rw [List.get_eq_getElem,List.getElem_finRange]
  rfl

omit h in
private theorem preserved_eq (t : RowCut) :
    BlockRun.retained t.checks ((List.finRange t.x.N.m).map t.x.N.a) = t.preserved := by
  unfold BlockRun.retained BlockRun.tests RowCut.preserved preservingRows RowCut.checks
  rfl

theorem checkSize : Num Γ (fun i => (b i).checks.length) :=
    (h.k.mul h.visible.data.n).congr fun i =>
      (preservationTests_length (C := (b i).x.N.C) (b i).x.N.b (b i).rs).symm

set_option maxHeartbeats 350000 in
theorem preservingWord : Word Γ (fun i => Elimination.rows
    (Coordinates.fromBasis (tower (b i).x.B.e (b i).x.N.a)).tests (b i).preserved) := by
  refine LinearTests.finish (Γ := Γ) (p := fun i => (b i).x.B.p) (K := fun i => (b i).x.B.F)
    (n := fun i => (b i).x.N.m) (k := fun i => (b i).x.B.k)
    (V := fun i => (b i).x.N.C) (b := fun i => (b i).x.B.e)
    (fun i => (b i).x.N.a) h.visible.field h.visible.data.m
    (fun i => (b i).checks) h.checkSize ?_ (fun i => (List.finRange (b i).x.N.m).map (b i).x.N.a)
    (fun i => (b i).preserved) (fun i => preserved_eq (b i)) h.algebraAxes
  intro β Δ e inc j hj γ Θ f nxt u hu
  exact h.family inc j hj nxt u hu

theorem preserved : Archive.Visible Γ (fun i => (b i).x.algebraRow) (fun i => (b i).preserved) := by
  let l := fun i => (b i).preserved
  let c := fun i => (Coordinates.fromBasis (tower (b i).x.B.e (b i).x.N.a)).tests
  have n := Nonunit.basis_width (fun i => (b i).x.algebraFrame)
    (h.visible.data.m.mul h.visible.field.size)
  exact Archive.visible (Elimination.count (cs := c) (xs := l) h.preservingWord)
    (Elimination.all_rows (cs := c) (xs := l) n h.preservingWord)

theorem lifted : Archive.Visible Γ (fun i c => (b i).x.algebraRow c.val)
    (fun i => (b i).lifted) := by
  apply Archive.Records.congr h.preserved
  intro i
  dsimp only
  rw [← internalRows_val (b i).preserved (b i).preserved_span,List.map_map]
  rfl

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
