module

public import GIReduce.LogSquared.Coordinates.NativePermutation
public import GIReduce.LogSquared.Coordinates.NativeKernel
public import GIReduce.LogSquared.Coordinates.Cutoff
public import GIReduce.Bound.Ordinary.TopPrincipal.Selection.SlotSplit

@[expose] public section

/-!
# The four retained subsets at a refined label
-/

namespace GI.LogSquared.Coordinates
open GI.FiniteAlgebra GI.Vector.Coordinates Module Submodule
open GI.LogSquared.Classical GI.LogSquared.Classical.Natural GI.LogSquared.Classical.Twist.Data

variable {E V : Type} [Field E] [AddCommGroup V] [Module E V]

noncomputable section
open GI.Vector.Affine GI.LogSquared.Models

namespace Native

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} {C : N.Chief}

open Equiv GI.Vector.Source
variable [Nontrivial N.V] [DecidableEq P]


structure Row (C : N.Chief) where
  label : (simpleSlots C).Label
  group : Subgroup N.G
  fixed : ∀ g : group, (simpleSlots C).labels.act label g.val = label

attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

def row (C : N.Chief) (c : CoverFacts) (main : GI.CFSG) (a : (joined C c main).I) :
    Row C where
  label i := (a (.inl i)).1
  group := (joined C c main).labels.stabilizer a
  fixed g := by
    have h : (joined C c main).labels.act a g.val = a := g.property
    funext i
    exact congrArg Prod.fst (congrFun h (Sum.inl i))

namespace Row
variable (R : Row C)

abbrev perm := C.activePerm.comp R.group.subtype

abbrev sets (i : C.activeSlots) (hi : compress C i) :
    Fin 4 → Finset (letters C i hi) := (simpleSlots C).B R.label i hi

abbrev size (i : C.activeSlots) (hi : compress C i) := (Atoms.letters (R.sets i hi)).card

def large (i : C.activeSlots) : Prop :=
  ∃ hi : compress C i, Cutoff.threshold N.action.weight ≤ R.size i hi + 2

instance decLarge : DecidablePred R.large := fun i =>
  if hi : compress C i then
    decidable_of_iff (Cutoff.threshold N.action.weight ≤ R.size i hi + 2)
      ⟨fun h => ⟨hi,h⟩,fun ⟨_,h⟩ => h⟩
  else .isFalse fun ⟨h,_⟩ => hi h

theorem stable_size (g : R.group) (i : C.activeSlots) (hi : compress C i) :
    R.size (R.perm g i) ((stable C i g.val).mpr hi) = R.size i hi := by
  have h := congrArg Finset.card ((simpleSlots C).moves_letters R.label (R.fixed g) i hi)
  rw [Finset.card_map] at h
  exact h

def split : SlotSplit R.perm where
  large := R.large
  stable g i := by
    constructor
    · rintro ⟨hj,h⟩
      have hi := (stable C i g.val).mp hj
      exact ⟨hi,by rw [← R.stable_size g i hi]; exact h⟩
    rintro ⟨hi,h⟩
    exact ⟨(stable C i g.val).mpr hi,by rw [R.stable_size]; exact h⟩

abbrev Big := R.split.Big
abbrev Small := R.split.Small

theorem compressed (i : R.Big) : compress C i.val := i.property.choose

abbrev labels (i : R.Big) := R.sets i.val (R.compressed i)

theorem large_test (i : R.Big) :
    Cutoff.threshold N.action.weight ≤ (Atoms.letters (R.labels i)).card + 2 :=
  i.property.choose_spec

theorem small_test (i : R.Small) (hi : compress C i.val) :
    R.size i.val hi + 2 < Cutoff.threshold N.action.weight :=
  Nat.lt_of_not_ge fun h => i.property ⟨hi,h⟩

end Row

end Native
end

end GI.LogSquared.Coordinates

