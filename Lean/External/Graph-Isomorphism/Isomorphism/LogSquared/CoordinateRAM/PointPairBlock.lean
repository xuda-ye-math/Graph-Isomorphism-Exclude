module

public import Isomorphism.LogSquared.CoordinateRAM.PointPairRetained
public import Isomorphism.LogSquared.CoordinateRAM.PointWholeOrder

@[expose] public section

/-! # The zero-pairing predicate is invariant under the change of block representative -/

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



theorem pair_whole (a : Whole C c main O) :
    chartPair (localChart R c main O (.inr a)) =
      chartPair (Row.wholePick c main O a).chart :=
  transport_pair rfl (group_whole R c main O a) rfl (chart_whole R c main O a)

variable [Fintype (Whole C c main O)] (D : SlotOrbit (R.blockPerm c main O))

abbrev pairAtRow (r : R.Rows c main O) :=
  chartPair (R.rowPick c main O D ((R.layout c main O D).color r)).chart

abbrev pairOfBlock (x : R.Blocks c main O) :=
  selectedPair C (O.embed (O.kind (R.underlying c main O x)))

omit [Fintype (Whole C c main O)] in
theorem pair_block_at (x : R.Blocks c main O)
    (hx : Cutoff.threshold N.action.weight ≤ R.weight c main O (.inl x)) :
    chartPair (localChart R c main O x) = pairOfBlock R c main O x := by
  cases x with
  | inl z => exact absurd hx (R.light z).not_ge
  | inr z => exact (pair_whole R c main O z).trans (plain_pair c main O z hx)

theorem rename_pair {T U : Type} [Group T] [Group U] {w : ℕ}
    (L : LinearChart T w) (e : T ≃* U) : chartPair (L.rename e) = chartPair L := rfl

theorem pair_row_at (x : R.Blocks c main O)
    (hx : Cutoff.threshold N.action.weight ≤
      R.widthByType c main O D ((R.layout c main O D).color (.inl x))) :
    pairAtRow R c main O D (.inl x) = pairOfBlock R c main O x := by
  refine (rename_pair (localChart R c main O (D.embed (D.kind x)))
    (OrbitTable.equivalence D (R.Local c main O) (D.kind x))).trans ?_
  refine (pair_block_at R c main O (D.embed (D.kind x)) hx).trans ?_
  unfold pairOfBlock
  rw [kind_at R c main O D]

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
