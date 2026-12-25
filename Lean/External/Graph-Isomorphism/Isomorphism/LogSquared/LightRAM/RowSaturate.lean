module

public import Isomorphism.LogSquared.LightRAM.RowClosure

@[expose] public section

/-! # Recover the saturated algebra with the native number of rounds -/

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

open Elimination
theorem columns : Num Γ (fun i => (b i).cols.tests.length) :=
  Nonunit.basis_width (fun i => tower (b i).x.B.e (b i).slotBasis)
    ((h.k.mul h.k).mul h.visible.field.size)

theorem spanProducts (xs : ∀ i, List (RowEnd (b i).x.B.F (b i).U))
    (hx : Word Γ (fun i => Elimination.rows (b i).cols.tests (xs i))) :
    BlockRun.Operators (fun i => (b i).cols.tests)
      (fun i => (xs i).map (LinearMap.mulLeft (b i).x.B.F)) (fun _ f v => f v) Γ := by
  refine ⟨(Elimination.count (cs := fun i => (b i).cols.tests) (xs := xs) hx).congr
    (fun _ => (List.length_map _).symm),?_⟩
  intro β Δ e inc j hj v hv
  let l := fun i => Fin.cast (List.length_map _) (j i)
  have r := Elimination.row_at (Γ := Δ) (xs := fun i => xs (e i))
    (cs := fun i => (b (e i)).cols.tests) (h.columns.weaken inc) (hx.weaken inc) (i := l) hj
  apply ((h.pull (Δ := Δ) e inc.port inc.value).multiply _ v r hv).congr
  intro i
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

theorem saturate (xs : ∀ i, List (RowEnd (b i).x.B.F (b i).U))
    (hx : Word Γ (fun i => Elimination.rows (b i).cols.tests (xs i))) :
    Word Γ (fun i => Elimination.rows (b i).cols.tests (FiniteAlgebra.saturate
      (Coordinates.fromBasis (b i).slotBasis).tests
      ((xs i).map (LinearMap.mulLeft (b i).x.B.F)) [1]
      (Coordinates.fromBasis (b i).slotBasis).tests.length)) := by
  apply (AlgebraRound.close (fun i => (b i).slotBasis) h.visible.field (h.k.mul h.k)
    _ (h.spanProducts xs hx) (fun _ => 1) h.identityRow).congr
  intro i
  simp only [Coordinates.fromBasis,List.length_map,List.length_finRange]

end View

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.LightRAM
