module

public import Isomorphism.First.Enumeration.Mixed.Atoms.Components

@[expose] public section

/-!
# Stationary words on a moving-slot orbit
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief.AtomRow

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

attribute [local irreducible] GI.Vector.Affine.Frame.Chief.letterCount

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}
    (z : C.AtomRow)


variable (u : z.subgroup)

abbrev previousSlot (a : z.Small) : z.Small := (z.split.moving u.val)⁻¹ a

theorem previous_color (a : z.Small) :
    z.table.color (.inl (z.previousSlot u a)) = z.table.color (.inl a) := by
  have h := z.orbit.kind_stable u.val⁻¹ a
  rw [map_inv] at h
  exact congrArg Sum.inl h

abbrev localLoop (a : z.Small) : SlotOrbit.Fix z.split.moving (z.representative a) :=
  z.orbit.transitions.step (z.orbit.kind a) u.val a rfl

abbrev orbitWord (a : z.Small) : C.slotFix (z.representative a).val :=
  z.upAt (z.representative a) (z.localLoop u a)

theorem orbitWord_value (a : z.Small) :
    (z.orbitWord u a).val =
      (z.orbit.transport (z.split.moving u.val a) * u.val * (z.orbit.transport a)⁻¹).val := rfl

abbrev multiplier (a : z.Small) : z.DataGroup :=
  z.injectAt a ((z.smallGroup (z.representative a)).read (z.localLoop u a))

def baseValue : z.Address → z.DataGroup
  | .inl a => z.multiplier u (z.previousSlot u a)
  | .inr _ => 1
end GI.Vector.Affine.Frame.Chief.AtomRow

end
