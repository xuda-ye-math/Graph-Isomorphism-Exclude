module

public import GIReduce.LogSquared.Coordinates.SpectralTest
public import GIReduce.LogSquared.Coordinates.Row

@[expose] public section

/-! # Identify the four subsets of a physical row at their actual ranks -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.FiniteAlgebra GI.Vector.Coordinates Module
open GI.Vector.Affine GI.LogSquared.Models
open GI.Vector.Coordinates.Decompose.Effective
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)


namespace Physical
variable (c : CoverFacts) (main : GI.CFSG)

abbrev retained (r : Row C c main) (a : C.activeSlots) (ha : compress C a) :=
  (row C c main (label C c main r)).sets a ha

variable (a : C.activeSlots) (ha : compress C a)
abbrev masks := Binary.labels (count C a ha) (width C a ha)

set_option maxHeartbeats 650000 in
private theorem readKey (D : Digit ((simpleSlots C).pieces a).I)
    (e : D = subset C a ha) (k : Fin D.count) :
    ∃ j : Fin (masks C a ha).length, j.val = k.val ∧
      ((simpleSlots C).optional a).read ha (D.key k) = (masks C a ha).get j := by
  subst D
  refine ⟨k,rfl,?_⟩
  exact (((simpleSlots C).optional a).read ha).apply_symm_apply ((masks C a ha).get k)

theorem subsetAt (r : Row C c main) (j : Fin 4) :
    ∃ l : Fin (masks C a ha).length,
      l.val = ((rows C c main).get r (.inl (.inl (a,j)))).val ∧
      retained C c main r a ha j = ((masks C a ha).get l).val := by
  obtain ⟨l,hl,he⟩ := readKey C a ha (active C a)
    (dite_eq_left ha) ((rows C c main).get r (.inl (.inl (a,j))))
  exact ⟨l,hl,congrArg Subtype.val he⟩

end Physical

end GI.LogSquared.Coordinates.Native
end
