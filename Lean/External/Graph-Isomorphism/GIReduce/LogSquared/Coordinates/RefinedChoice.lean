module

public import GIReduce.LogSquared.Coordinates.RefinedFactors

@[expose] public section

/-! # Select the old four quotients or the additional one-dimensional quotient -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.LogSquared.Models
open scoped TensorProduct
attribute [local instance] Frame.FourthPower.spaceGroup Frame.FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [Nontrivial N.V] [DecidableEq P] (C : N.Chief)

open GI.Vector.Coordinates GI.Vector.Affine.Frame GI.FiniteAlgebra Module
open FourthPower Decompose Decompose.Effective
open scoped _root_.Classical

namespace Physical
variable (c : CoverFacts) (main : GI.CFSG) (r : Physical.Row C c main)

section
variable {E U : Type} [Field E] [AddCommGroup U] [Module E U] (P Q : Pieces E U)
    (b : Bool) (hp : Nonempty P.I) (hq : Nonempty Q.I)
    (j : (Combine.attach P Q b hp hq).I) (T : End E U)

def preservesOne (a : P.I) (S : End E U) := PreservesQuotient (P.q a) S

private theorem selectOld (h : b = false) (ok : PreservesQuotient (P.q j.1) T) :
    PreservesQuotient ((Combine.attach P Q b hp hq).q j) T := by
  subst b
  exact ok

private theorem selectNew (h : b = true) (ok : PreservesQuotient (Q.q j.2) T) :
    PreservesQuotient ((Combine.attach P Q b hp hq).q j) T := by
  subst b
  exact ok
end

variable (i : C.activeSlots)

abbrev keys := (label C c main r (.inl i)).1

theorem fromOld (T : ActiveEnd C i) (off : (refined C c main).rows i = none)
    (ok : PreservesQuotient (((simpleSlots C).pieces i).four.q (keys C c main r i)) T) :
    preservesAt C c main r i T := by
  let _ := C.fieldEquality
  let _ := finrank_pos_iff.mp ((simpleSlots C).positive i)
  let _ : Nontrivial (Space N.powerBase.K (C.movingSpace i)) :=
    finrank_pos_iff.mp (by rw [FourthPower.dimension]; exact pow_pos ((simpleSlots C).positive i) _)
  exact selectOld ((simpleSlots C).pieces i).four (choice ((refined C c main).rows i))
    ((refined C c main).rows i).isSome (Combine.inhabited _) (Combine.inhabited _)
    (label C c main r (.inl i)) T (by rw [off]; rfl) ok

theorem fromExtra (T : ActiveEnd C i) (on : ((refined C c main).rows i).isSome = true)
    (ok : let _ := C.fieldEquality; preservesOne (choice ((refined C c main).rows i))
            (label C c main r (.inl i)).2 T) :
    preservesAt C c main r i T := by
  let _ := C.fieldEquality
  let _ := finrank_pos_iff.mp ((simpleSlots C).positive i)
  let _ : Nontrivial (Space N.powerBase.K (C.movingSpace i)) :=
    finrank_pos_iff.mp (by rw [FourthPower.dimension]; exact pow_pos ((simpleSlots C).positive i) _)
  exact selectNew ((simpleSlots C).pieces i).four (choice ((refined C c main).rows i))
    ((refined C c main).rows i).isSome (Combine.inhabited _) (Combine.inhabited _)
    (label C c main r (.inl i)) T on ok

end Physical

end GI.LogSquared.Coordinates.Native
end
