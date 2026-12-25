module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Coordinates
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.WideBuilder

@[expose] public section

/-!
# Partition of the active slots at a numbered joint label

A recognized slot is large when the union of its four retained sets
passes the adaptive cutoff. A fixed slot has a canonical reading in
the ordered-set stabilizer, followed by its image on the atoms.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

structure AtomRow (C : N.Chief) where
  main : GI.CFSG.Factors
  row : Fin (Fintype.card (C.jointFamily main).I)

namespace AtomRow

variable (z : C.AtomRow)

abbrev scheme := C.jointScheme z.main
abbrev family := C.jointFamily z.main
abbrev label := z.family.numbering z.row
abbrev group := z.scheme.stabilizerOver (C.joint_count z.main) z.row
abbrev perm := C.activePerm.comp z.group.subtype
abbrev motion := z.scheme.numberedMotion (C.joint_count z.main) z.row
abbrev action := z.family.actionOver (C.joint_count z.main) z.row
abbrev simpleLabel : (C.simpleSlots z.main).Label := fun i => z.label (.inl i)

theorem simple_fixed (g : z.group) :
    (C.simpleSlots z.main).labels.act z.simpleLabel g.val = z.simpleLabel := by
  let k := z.family.stabilizer z.family.numbering z.row g
  exact funext fun i => congrFun k.property (.inl i)

abbrev sets (i : C.activeSlots) (hi : C.needsLetters i) :
    Fin 4 → Finset (C.lettersOf i z.main hi) :=
  (C.simpleSlots z.main).B z.simpleLabel i hi

def large (i : C.activeSlots) :=
  ∃ hi : C.needsLetters i, (adaptive d N.dimension).d + 2 < 2 ^ (letters (z.sets i hi)).card

instance decLarge : DecidablePred z.large := fun i =>
  if hi : C.needsLetters i then
    decidable_of_iff ((adaptive d N.dimension).d + 2 < 2 ^ (letters (z.sets i hi)).card)
      ⟨fun h => ⟨hi,h⟩,fun ⟨_,h⟩ => h⟩
  else .isFalse fun ⟨h,_⟩ => hi h

def split : SlotSplit z.perm where
  large := z.large
  stable g i := (C.simpleSlots z.main).stable_size z.simpleLabel (z.simple_fixed g) i _

abbrev Big := z.split.Big
abbrev Small := z.split.Small

theorem compressed (i : z.Big) : C.needsLetters i.val := i.property.choose

abbrev lettersAt (i : z.Big) := C.lettersOf i.val z.main (z.compressed i)
abbrev labels (i : z.Big) := z.sets i.val (z.compressed i)
abbrev ambient (i : C.activeSlots) (hi : C.needsLetters i) := (C.letterPerm i z.main hi).range

theorem preserve (i : C.activeSlots) (hi : C.needsLetters i) (g : SlotOrbit.Fix z.perm i)
    (j : Fin 4) (x : C.lettersOf i z.main hi) :
    C.letterPerm i z.main hi (SlotOrbit.up C.activePerm z.group i g) x ∈ z.sets i hi j ↔
      x ∈ z.sets i hi j := by
  let k := SlotOrbit.up C.activePerm z.group i g
  have h := (C.simpleSlots z.main).preserve z.simpleLabel (g := k.val)
    (z.simple_fixed g.val) i hi (C.slot_fixed i k) j x
  change (C.letterMove z.main k.val i i (C.slot_fixed i k) hi hi).symm x ∈ z.sets i hi j ↔
    x ∈ z.sets i hi j at h
  rw [C.letterMove_stabilizer z.main i hi k] at h
  exact h

def stationary (i : C.activeSlots) (hi : C.needsLetters i) :
    SlotOrbit.Fix z.perm i →* stabilizer (z.sets i hi) (z.ambient i hi) :=
  ((C.letterPerm i z.main hi).comp (SlotOrbit.up C.activePerm z.group i)).codRestrict _
    fun g => (mem_stabilizer _ _ _).mpr ⟨⟨_,rfl⟩,z.preserve i hi g⟩

abbrev readFixed (i : C.activeSlots) (hi : C.needsLetters i) :
    SlotOrbit.Fix z.perm i →* formal (z.sets i hi) (z.ambient i hi) :=
  (toFormal _ _).comp (z.stationary i hi)

abbrev J (i : z.Big) := z.ambient i.val (z.compressed i)

theorem hJ (i : z.Big) : alternatingGroup (z.lettersAt i) ≤ z.J i :=
  C.letterPerm_full _ _ _

abbrev q (i : z.Big) := z.stationary i.val (z.compressed i)
abbrev f := z.split.f
abbrev u := z.split.p z.labels z.J z.q
abbrev subgroup := z.split.subgroup z.labels z.J z.q

theorem large_test (i : z.Big) :
    (adaptive d N.dimension).d + 2 < 2 ^ (letters (z.labels i)).card :=
  i.property.choose_spec

theorem small_test (i : z.Small) (hi : C.needsLetters i.val) :
    2 ^ (letters (z.sets i.val hi)).card ≤ (adaptive d N.dimension).d + 2 :=
  le_of_not_gt fun h => i.property ⟨hi,h⟩

end AtomRow
end GI.Vector.Affine.Frame.Chief

end
