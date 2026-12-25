module

public import Isomorphism.LogSquared.CoordinateRAM.PointWidthRule

@[expose] public section

/-! # Lengths for the support chart and the two kinds of block -/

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


theorem light_length (x : R.Light) :
    (localChart R c main O (.inl x)).elements.rows.length = Nat.card (R.LightGroup x) :=
  Atoms.localList_card (R.sets x.val.val x.property) _ (R.alphabetGens x) (R.alphabet_top x)

theorem compressed_block (x : R.Blocks c main O)
    (hx : compress C (R.underlying c main O x)) :
    ∃ a : R.Light, a.val.val = R.underlying c main O x ∧
      (localChart R c main O x).elements.rows.length = Nat.card (R.LightGroup a) := by
  cases x with
  | inl a => exact ⟨a,rfl,light_length R c main O a⟩
  | inr b => exact (b.property.1 hx).elim

theorem plain_block (x : R.Blocks c main O)
    (hx : ¬compress C (R.underlying c main O x)) :
    ∃ a : Whole C c main O, a.val = R.underlying c main O x ∧
      (localChart R c main O x).elements.rows.length =
        (Row.wholePick c main O a).chart.elements.rows.length := by
  cases x with
  | inl a => exact (hx a.property).elim
  | inr b => exact ⟨b,rfl,rfl⟩

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
