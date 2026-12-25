module

public import Isomorphism.LogSquared.CoordinateRAM.PointActionLineUnits

@[expose] public section

/-! # Only the old projected matrix unit is needed at a surviving slot -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.CoordinatePlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.LogSquared.Coordinates GI.LogSquared.Coordinates.Native
open GI.FiniteAlgebra GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Source GI.Position.Batches
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

namespace Tape
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} (C : N.Chief)
    [Nontrivial N.V] [DecidableEq P] (c : CoverFacts) (main : GI.CFSG)
    (r : Physical.Row C c main)
open Module GI.Vector.Coordinates GI.Vector.Affine.Frame Native.Physical

open Decompose

variable (j k : ∀ x, Fin (width C c main (label C c main r) x))
    (A : ∀ i, ActiveEnd C i)

abbrev oldDigit (i : C.activeSlots) (he : (Native.refined C c main).rows i = none) :=
  Fin.cast (old_width C c main (label C c main r) i he) (j (.inl i))

abbrev oldUnit (i : C.activeSlots) (he : (Native.refined C c main).rows i = none) :=
  Units.matrix (activeBasis C c main (label C c main r) i)
    (oldDigit C c main r j i he) (oldDigit C c main r k i he)

theorem carry_old (i : C.activeSlots) (he : (Native.refined C c main).rows i = none)
    (u : slotsAt C c main (label C c main r) (.inl i)) :
    Native.identify C i c main (label C c main r) he (unitFamily C c main r j k (.inl i) u) =
      oldUnit C c main r j k i he (Native.identify C i c main (label C c main r) he u) :=
  TensorEntry.carried_unit (Native.identify C i c main (label C c main r) he)
    (activeBasis C c main (label C c main r) i) _
    (surviving_cell C c main (label C c main r) i he) (j (.inl i)) (k (.inl i)) u

abbrev oldProjection (i : C.activeSlots) :=
  (Native.original C c main (label C c main r)).projectAt i

theorem surviving_unit (i : C.activeSlots) (he : (Native.refined C c main).rows i = none)
    (ha : ∀ v, oldProjection C c main r i (A i v) =
      oldUnit C c main r j k i he (oldProjection C c main r i v)) :
    Compatible C c main r A (unitFamily C c main r j k) (.inl i) := by
  intro v
  apply (Native.identify C i c main (label C c main r) he).injective
  have hs := surviving_projection C c main (label C c main r) i he
  exact ((hs (A i v)).trans (ha v)).trans
    ((carry_old C c main r j k i he _).trans
      (congrArg (oldUnit C c main r j k i he) (hs v))).symm

end Tape

end GI.LogSquared.Wide.Wire.CoordinatePlay
end
