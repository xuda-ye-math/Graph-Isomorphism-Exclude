module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Extension

@[expose] public section

/-!
# Actions on the selected fourfold quotients

On each recognized slot, the subgroup fixing the four sets acts
through their formal image. The other slots retain the full fourth
power with its automorphism action.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

namespace AtomRow

variable (z : C.AtomRow) (i : C.activeSlots)

abbrev spaceAt := ((C.simpleSlots z.main).pieces i).four.W (z.simpleLabel i)
abbrev projectAt := ((C.simpleSlots z.main).pieces i).four.q (z.simpleLabel i)

abbrev fixedAt (g : SlotOrbit.Fix z.perm i) :=
  fourth N.powerBase.K ((C.fixedAction i).act (SlotOrbit.up C.activePerm z.group i g))

variable (hi : C.needsLetters i)

def observed : Normalized N.powerBase.K (formal (z.sets i hi) (z.ambient i hi)) (z.spaceAt i) :=
  ((C.simpleSlots z.main).optional i).atomicAction hi (z.simpleLabel i)
    (C.letterExtension i z.main hi)
    (numberedSection _ _ (C.letterExtension i z.main hi).full)
    (numberedSection_right _ _ _)

theorem observed_word (g : C.slotFix i) (k : stabilizer (z.sets i hi) (z.ambient i hi))
    (h : C.letterPerm i z.main hi g = k.val) :
    ∃ c : N.powerBase.Kˣ, ∀ v, z.projectAt i (fourth N.powerBase.K ((C.fixedAction i).act g) v) =
      (c : N.powerBase.K) • (z.observed i hi).act (toFormal _ _ k) (z.projectAt i v) := by
  apply ((C.simpleSlots z.main).optional i).atomic_factor hi (z.simpleLabel i)
    (C.letterExtension i z.main hi)
    (numberedSection _ _ (C.letterExtension i z.main hi).full)
    (numberedSection_right _ _ _) k ((C.fixedAction i).act g)
  have he : (C.letterPerm i z.main hi).rangeRestrict g =
      (⟨k.val,k.property.1⟩ : z.ambient i hi) := Subtype.ext h
  have ht := C.movingImage_factor i (C.letterPerm i z.main hi) (C.letterKernel i z.main hi) g
  rw [he] at ht
  exact ht

theorem observed_factor (g : SlotOrbit.Fix z.perm i) :
    ∃ c : N.powerBase.Kˣ, ∀ v, z.projectAt i (z.fixedAt i g v) =
      (c : N.powerBase.K) • (z.observed i hi).act (z.readFixed i hi g) (z.projectAt i v) :=
  z.observed_word i hi (SlotOrbit.up C.activePerm z.group i g) (z.stationary i hi g) rfl

abbrev bigAction (j : z.Big) := z.observed j.val (z.compressed j)

def intact (hn : ¬ C.needsLetters i) :
    Normalized N.powerBase.K (C.movingAut i).range (z.spaceAt i) :=
  ((C.simpleSlots z.main).optional i).plainAction (z.simpleLabel i) hn (C.plainExtension i)

theorem intact_word (hn : ¬ C.needsLetters i) (g : C.slotFix i) :
    ∃ c : N.powerBase.Kˣ, ∀ v, z.projectAt i (fourth N.powerBase.K ((C.fixedAction i).act g) v) =
      (c : N.powerBase.K) • (z.intact i hn).act ((C.movingAut i).rangeRestrict g) (z.projectAt i v) :=
  ((C.simpleSlots z.main).optional i).plain_factor (z.simpleLabel i) hn (C.plainExtension i)
    ((C.movingAut i).rangeRestrict g) ((C.fixedAction i).act g) (C.plainExtension_factor i g)

variable (j : z.Small)

def supported (L : z.GroupAt j) :=
  {T : Normalized N.powerBase.K L.L (z.spaceAt j.val) //
    ∀ g : SlotOrbit.Fix z.split.moving j, ∃ c : N.powerBase.Kˣ, ∀ v,
      z.projectAt j.val (z.fixedAt j.val (z.split.atSmall j g) v) =
        (c : N.powerBase.K) • T.act (L.read g) (z.projectAt j.val v)}

def supportAt : z.supported j (z.smallGroup j) := by
  by_cases h : C.needsLetters j.val
  · rw [z.smallGroup_atomic j h]
    exact ⟨z.observed j.val h,fun g => z.observed_factor j.val h (z.split.atSmall j g)⟩
  rw [z.smallGroup_plain j h]
  exact ⟨z.intact j.val h,fun g =>
    z.intact_word j.val h (SlotOrbit.up C.activePerm z.group j.val (z.split.atSmall j g))⟩

abbrev smallAction := (z.supportAt j).val

theorem small_factor (g : SlotOrbit.Fix z.split.moving j) :
    ∃ c : N.powerBase.Kˣ, ∀ v,
      z.projectAt j.val (z.fixedAt j.val (z.split.atSmall j g) v) =
        (c : N.powerBase.K) • (z.smallAction j).act ((z.smallGroup j).read g)
          (z.projectAt j.val v) :=
  (z.supportAt j).property g

end AtomRow
end GI.Vector.Affine.Frame.Chief

end
