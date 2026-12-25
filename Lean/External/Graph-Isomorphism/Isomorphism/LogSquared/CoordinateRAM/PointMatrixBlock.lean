module

public import Isomorphism.LogSquared.CoordinateRAM.PointMatrixCases

@[expose] public section

/-! # The selected matrix predicate is invariant under the change of block representative -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Source GI.Vector.Affine
open GI.LogSquared.Models

namespace RowPoints
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief} [Nontrivial N.V] [DecidableEq P]
    (R : Row C) (c : CoverFacts) (main : GI.CFSG) (O : SlotOrbit C.activePerm)

open scoped _root_.Classical



variable [Fintype (Whole C c main O)] (D : SlotOrbit (R.blockPerm c main O))

abbrev matrixTestAt (r : R.Rows c main O) :=
  chartTest (R.rowPick c main O D ((R.layout c main O D).color r)).chart

abbrev matrixTestOf (x : R.Blocks c main O) :=
  selectedMatrix C (O.embed (O.kind (R.underlying c main O x)))

omit [Fintype (Whole C c main O)] in
theorem test_block_at (x : R.Blocks c main O)
    (hx : Cutoff.threshold N.action.weight ≤ R.weight c main O (.inl x)) :
    chartTest (localChart R c main O x) = matrixTestOf R c main O x := by
  cases x with
  | inl z => exact absurd hx (R.light z).not_ge
  | inr z => exact (matrix_whole R c main O z).trans (plain_matrix c main O z hx)

theorem rename_test {T U : Type} [Group T] [Group U] {w : ℕ}
    (L : LinearChart T w) (e : T ≃* U) : chartTest (L.rename e) = chartTest L := rfl

theorem test_row_at (x : R.Blocks c main O)
    (hx : Cutoff.threshold N.action.weight ≤
      R.widthByType c main O D ((R.layout c main O D).color (.inl x))) :
    matrixTestAt R c main O D (.inl x) = matrixTestOf R c main O x := by
  refine (rename_test (localChart R c main O (D.embed (D.kind x)))
    (OrbitTable.equivalence D (R.Local c main O) (D.kind x))).trans ?_
  refine (test_block_at R c main O (D.embed (D.kind x)) hx).trans ?_
  unfold matrixTestOf
  rw [kind_at R c main O D]

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
