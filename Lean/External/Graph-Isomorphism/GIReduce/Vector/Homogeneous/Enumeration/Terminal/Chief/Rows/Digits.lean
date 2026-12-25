module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Order

@[expose] public section

/-!
# Reading the listed subset at an active digit
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

variable (C) (main : GI.CFSG.Factors)

open Decompose.Effective

theorem jointRows_bound : (C.jointRows main).length ≤ N.dimension ^ 132 := by
  rw [← Fintype.card_fin (C.jointRows main).length,Fintype.card_congr (C.jointLabel main)]
  exact C.joint_count main

variable (a : C.activeSlots) (h : C.needsLetters a)

abbrev masks := Binary.labels (C.letterCount a main h) (C.chosenWidth main a h)

theorem activeDigit_count : (C.activeDigit main a).count = (C.masks main a h).length := by
  rw [activeDigit,dite_eq_left h]
  rfl

set_option maxHeartbeats 600000 in
private theorem decode_mask (D : Digit ((C.simpleSlots main).pieces a).I)
    (e : D = C.subsetDigit main a h) (k : Fin D.count) :
    ∃ j : Fin (C.masks main a h).length, j.val = k.val ∧
      ((C.simpleSlots main).optional a).read h (D.key k) = (C.masks main a h).get j := by
  subst D
  refine ⟨k,rfl,?_⟩
  exact (((C.simpleSlots main).optional a).read h).apply_symm_apply ((C.masks main a h).get k)

theorem read_mask (r : Fin (C.jointRows main).length) (j : Fin 4) :
    ∃ l : Fin (C.masks main a h).length,
      l.val = ((C.jointRows main).get r (.inl (a,j))).val ∧
      (C.atRow main r).sets a h j = ((C.masks main a h).get l).val := by
  obtain ⟨l,hl,he⟩ := C.decode_mask main a h (C.activeDigit main a)
    (dite_eq_left h) ((C.jointRows main).get r (.inl (a,j)))
  refine ⟨l,hl,?_⟩
  change (((C.simpleSlots main).optional a).read h
    ((C.atRow main r).label (.inl a) j)).val = _
  rw [C.atRow_label main]
  exact congrArg Subtype.val he

end GI.Vector.Affine.Frame.Chief

end
