module

public import Isomorphism.LogSquared.CoordinateRAM.PointChartCases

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

abbrev operationsAt (r : R.Rows c main O) :=
  chartActions (R.rowPick c main O D ((R.layout c main O D).color r)).chart

abbrev operationsOf (x : R.Blocks c main O) :=
  selectedActions C (O.embed (O.kind (R.underlying c main O x)))

omit [Fintype (Whole C c main O)] in
theorem actions_block_at (x : R.Blocks c main O)
    (hx : Cutoff.threshold N.action.weight ≤ R.weight c main O (.inl x)) :
    chartActions (localChart R c main O x) = operationsOf R c main O x := by
  cases x with
  | inl z => exact absurd hx (R.light z).not_ge
  | inr z => exact (actions_whole R c main O z).trans (plain_actions c main O z hx)

theorem rename_actions {T U : Type} [Group T] [Group U] {w : ℕ}
    (L : LinearChart T w) (e : T ≃* U) : chartActions (L.rename e) = chartActions L := rfl

theorem actions_row_at (x : R.Blocks c main O)
    (hx : Cutoff.threshold N.action.weight ≤
      R.widthByType c main O D ((R.layout c main O D).color (.inl x))) :
    operationsAt R c main O D (.inl x) = operationsOf R c main O x := by
  refine (rename_actions (localChart R c main O (D.embed (D.kind x)))
    (OrbitTable.equivalence D (R.Local c main O) (D.kind x))).trans ?_
  refine (actions_block_at R c main O (D.embed (D.kind x)) hx).trans ?_
  unfold operationsOf
  rw [kind_at R c main O D]

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
