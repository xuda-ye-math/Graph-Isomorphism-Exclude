module

public import Isomorphism.LogSquared.CoordinateRAM.PointRetainedSize

@[expose] public section

/-! # Reduce a retained block to the recognition result at the original slot orbit -/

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


theorem plain_length (x : R.Blocks c main O)
    (hx : ¬compress C (R.underlying c main O x)) :
    (localChart R c main O x).elements.rows.length =
      outcomeLength c main (O.embed (O.kind (R.underlying c main O x))) := by
  obtain ⟨a,ha,h⟩ := plain_block R c main O x hx
  rw [h,whole_length,ha]

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
