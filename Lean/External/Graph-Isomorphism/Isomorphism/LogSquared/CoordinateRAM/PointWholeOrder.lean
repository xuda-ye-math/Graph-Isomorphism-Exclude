module

public import Isomorphism.LogSquared.CoordinateRAM.PointFiber

@[expose] public section

/-! # The whole-block chart and the representative of its original orbit -/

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

theorem group_whole (a : Whole C c main O) :
    HEq (R.localInstance c main O (.inr a)) (inferInstance : Group (Row.WholeGroup c main O a)) :=
  HEq.rfl

theorem chart_whole (a : Whole C c main O) :
    HEq (localChart R c main O (.inr a)) (Row.wholePick c main O a).chart := HEq.rfl

variable [Fintype (Whole C c main O)] (D : SlotOrbit (R.blockPerm c main O))

omit [Fintype (Whole C c main O)] in
theorem kind_at (x : R.Blocks c main O) :
    O.kind (R.underlying c main O (D.embed (D.kind x))) =
      O.kind (R.underlying c main O x) := by
  rw [← D.kind_target,R.underlying_perm]
  exact O.kind_stable (D.transport x).val.val _

end RowPoints

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
