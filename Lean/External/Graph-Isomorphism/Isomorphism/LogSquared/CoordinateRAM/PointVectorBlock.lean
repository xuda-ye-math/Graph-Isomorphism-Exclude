module

public import Isomorphism.LogSquared.CoordinateRAM.PointWholeOrder
public import Isomorphism.LogSquared.CoordinateRAM.PointVectorRetained

@[expose] public section

/-! # Changing a block representative preserves the original slot orbit -/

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

abbrev vectorCountAt (r : R.Rows c main O) :=
  (R.rowPick c main O D ((R.layout c main O D).color r)).chart.vectors.rows.length

abbrev vectorCountOf (x : R.Blocks c main O) :=
  selectedVectors C (O.embed (O.kind (R.underlying c main O x)))

omit [Fintype (Whole C c main O)] in
theorem at_block (x : R.Blocks c main O)
    (hx : Cutoff.threshold N.action.weight ≤ R.weight c main O (.inl x)) :
    (localChart R c main O x).vectors.rows.length = vectorCountOf R c main O x := by
  cases x with
  | inl z => exact absurd hx (R.light z).not_ge
  | inr z => exact plain_vectors R c main O z hx

theorem at_row (x : R.Blocks c main O)
    (hx : Cutoff.threshold N.action.weight ≤
      R.widthByType c main O D ((R.layout c main O D).color (.inl x))) :
    vectorCountAt R c main O D (.inl x) = vectorCountOf R c main O x := by
  refine (at_block R c main O (D.embed (D.kind x)) hx).trans ?_
  unfold vectorCountOf
  rw [kind_at R c main O D]

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
