module

public import Isomorphism.LogSquared.CoordinateRAM.PointRows

@[expose] public section

/-! # Read projected rows at a block representative and at a letter -/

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
    [Fintype (Whole C c main O)] (D : SlotOrbit (R.blockPerm c main O))

abbrev localChart (z : R.Blocks c main O) := (R.blockPick c main O z).chart

abbrev localValues (z : R.Blocks c main O) :=
  let B := localChart R c main O z
  B.elements.rows.map B.project

abbrev fiber (i : R.Rows c main O) :=
  ChartNumber.localRows (R.layout c main O D)
    (w := R.widthByType c main O D) (fun j => (R.rowPick c main O D j).chart) i

theorem rename_rows {T U : Type} [Group T] [Group U] {w : ℕ} (B : LinearChart T w)
    {K : Subgroup U} (e : T ≃* K) :
    ((B.rename e).elements.rows.map (B.rename e).project).map Subtype.val =
      (B.elements.rows.map B.project).map (K.subtype.comp e.toMonoidHom) := by
  rw [List.map_map,List.map_map]
  rfl

theorem block_fiber (z : R.Blocks c main O) :
    (fiber R c main O D (.inl z)).map Subtype.val =
      (localValues R c main O (D.embed (D.kind z))).map
        (OrbitTable.insert D (R.Local c main O) (D.kind z)) :=
  rename_rows (localChart R c main O (D.embed (D.kind z)))
    (OrbitTable.equivalence D (R.Local c main O) (D.kind z))

theorem block_length (z : R.Blocks c main O) :
    (fiber R c main O D (.inl z)).length =
      (localChart R c main O (D.embed (D.kind z))).elements.rows.length := by
  have h := congrArg List.length (block_fiber R c main O D z)
  simp only [List.length_map,localValues] at h
  exact h

theorem letter_fiber (x : R.Marked) : fiber R c main O D (.inr x) = [1] := rfl

theorem letter_value (x : R.Marked) (g : (R.layout c main O D).locals
    ((R.layout c main O D).color (.inr x))) : g.val = 1 :=
  (show g.val ∈ (⊥ : Subgroup (OrbitTable.Base D (R.Local c main O))) from g.property)

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
