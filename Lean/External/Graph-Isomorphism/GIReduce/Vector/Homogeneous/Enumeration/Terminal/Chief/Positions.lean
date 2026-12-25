module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Partition
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Listings

@[expose] public section

/-!
# Positions in active-slot order

Moving positions come first. The remaining positions are retained
letters on the large slots, in the order of each slot's recognition
algorithm. Each contributing pattern is nonempty and has size at least
five, as required by the alternating action on the atom.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

namespace AtomRow

variable (z : C.AtomRow)

abbrev smallList := z.split.smallList C.activeRows
abbrev bigList := z.split.bigList C.activeRows

theorem smallList_full : ∀ x, x ∈ z.smallList :=
  z.split.smallList_full C.activeRows C.activeRows_spec.full

theorem bigList_full : ∀ x, x ∈ z.bigList :=
  z.split.bigList_full C.activeRows C.activeRows_spec.full

abbrev alphabet (i : z.Big) : List (z.lettersAt i) := List.finRange _

abbrev positionLetters := z.split.positionLetters C.activeRows z.labels z.alphabet

abbrev positions := z.split.positions C.activeRows z.labels z.alphabet

theorem positions_full : ∀ x, x ∈ z.positions :=
  z.split.positions_full C.activeRows C.activeRows_spec.full z.labels z.alphabet
    (fun _ x => List.mem_finRange x)

theorem positions_nodup : z.positions.Nodup :=
  z.split.positions_nodup C.activeRows z.labels z.alphabet

abbrev orbit :=
  SlotOrbit.scan z.split.moving (z.scheme.labelGens (C.joint_count z.main) z.row)
    (z.scheme.labelGens_top (C.joint_count z.main) z.row) z.smallList z.smallList_full

end AtomRow
end GI.Vector.Affine.Frame.Chief

end
