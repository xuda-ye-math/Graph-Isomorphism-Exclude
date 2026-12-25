module

public import Isomorphism.LogSquared.CoordinateRAM.PointPlainLaw
public import Isomorphism.LogSquared.CoordinateRAM.PointSignedLaw

@[expose] public section

/-! # Renaming a block chart changes the target only -/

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


open PointBoard

theorem rename_law {T U : Type} [Group T] [Group U] {w : ℕ} (B : LinearChart T w)
    {K : Subgroup U} (e : T ≃* K) :
    law (B.rename e).elements.rows = law B.elements.rows := rfl

theorem block_law (z : R.Blocks c main O) :
    law (R.rowPick c main O D ((R.layout c main O D).color (.inl z))).chart.elements.rows =
      law (localChart R c main O (D.embed (D.kind z))).elements.rows :=
  rename_law (localChart R c main O (D.embed (D.kind z)))
    (OrbitTable.equivalence D (R.Local c main O) (D.kind z))

omit [Fintype (Whole C c main O)] in
theorem signed_law (z : R.Light) :
    law (localChart R c main O (.inl z)).elements.rows =
    law (Atoms.localList (R.sets z.val.val z.property)
      (Native.Row.ambient z.val.val z.property) (R.alphabetGens z) (R.alphabet_top z)) := rfl

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
