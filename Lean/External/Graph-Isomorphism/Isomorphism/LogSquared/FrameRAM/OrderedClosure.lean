module

public import Isomorphism.LogSquared.FrameRAM.OrderedProducts

@[expose] public section

/-! # Saturate the local operator algebra in a bounded matrix space -/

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

open Elimination
theorem columns : Num Γ (fun i => (b i).cols.tests.length) :=
  Nonunit.basis_width (fun i => ExtensionRows.tower (b i).node.B.field (b i).slotBasis)
    ((h.k.mul h.k).mul h.data.field.size)

theorem spanProducts (xs : ∀ i, List (RowEnd (b i).node.F (b i).U))
    (hx : Word Γ (fun i => Elimination.rows (b i).cols.tests (xs i))) :
    BlockRun.Operators (fun i => (b i).cols.tests)
      (fun i => (xs i).map (LinearMap.mulLeft (b i).node.F)) (fun _ f v => f v) Γ := by
  refine ⟨(Elimination.count (cs := fun i => (b i).cols.tests) (xs := xs) hx).congr
    (fun _ => (List.length_map _).symm),?_⟩
  intro β Δ e inc j hj v hv
  let l := fun i => Fin.cast (List.length_map _) (j i)
  have r := Elimination.row_at (Γ := Δ) (xs := fun i => xs (e i))
    (cs := fun i => (b (e i)).cols.tests) (h.columns.weaken inc) (hx.weaken inc) (i := l) hj
  apply ((h.pull inc).multiply _ v r hv).congr
  intro i
  simp only [List.get_eq_getElem,List.getElem_map]
  rfl

theorem saturate (xs : ∀ i, List (RowEnd (b i).node.F (b i).U))
    (hx : Word Γ (fun i => Elimination.rows (b i).cols.tests (xs i))) :
    Word Γ (fun i => Elimination.rows (b i).cols.tests (FiniteAlgebra.saturate
      (Coordinates.fromBasis (b i).slotBasis).tests
      ((xs i).map (LinearMap.mulLeft (b i).node.F)) [1]
      (Coordinates.fromBasis (b i).slotBasis).tests.length)) := by
  apply (LightRAM.AlgebraRound.close (fun i => (b i).slotBasis) h.data.field (h.k.mul h.k)
    _ (h.spanProducts xs hx) (fun _ => 1) h.identityRow).congr
  intro i
  simp only [Coordinates.fromBasis,List.length_map,List.length_finRange]

end Read


end Sheet

end Node

end GI.LogSquared.FrameRAM
end
