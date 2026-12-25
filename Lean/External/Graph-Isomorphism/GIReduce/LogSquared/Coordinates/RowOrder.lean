module

public import GIReduce.LogSquared.Coordinates.RowAxes

@[expose] public section

/-! # Explicit physical order on the refined labels -/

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


instance radix_ne : ∀ x, NeZero (radix C c main x)
  | .inl (.inl (i,_)) => (active C i).ne
  | .inl (.inr j) => C.lineCount_ne j
  | .inr i => (extra C c main i).ne

open scoped _root_.Classical

abbrev rows := indices (radix C c main) (axes C)

theorem listed : Listing (rows C c main) := indices_listing _ (axes_spec C)

abbrev Digits := ∀ x, Fin (radix C c main x)

set_option maxHeartbeats 500000 in
def decode : Digits C c main ≃ (joined C c main).I where
  toFun a
    | .inl i => (fun k => (active C i).key (a (.inl (.inl (i,k)))),
      (extra C c main i).key (a (.inr i)))
    | .inr j => (C.lineKeys j (a (.inl (.inr j))),())
  invFun b
    | .inl (.inl (i,k)) => (active C i).key.symm ((b (.inl i)).1 k)
    | .inl (.inr j) => (C.lineKeys j).symm (b (.inr j)).1
    | .inr i => (extra C c main i).key.symm (b (.inl i)).2
  left_inv a := by
    funext x
    rcases x with ((⟨i,k⟩ | j) | i)
    · exact (active C i).key.symm_apply_apply _
    · exact (C.lineKeys j).symm_apply_apply _
    · exact (extra C c main i).key.symm_apply_apply _
  right_inv b := by
    funext x
    change C.activeSlots ⊕ C.otherSlots at x
    cases x with
    | inl i =>
      apply Prod.ext
      · funext k
        exact (active C i).key.apply_symm_apply _
      exact (extra C c main i).key.apply_symm_apply _
    | inr j =>
      apply Prod.ext
      · exact (C.lineKeys j).apply_symm_apply _
      rfl

abbrev label := (listed C c main).orderEquiv.trans (decode C c main)

abbrev order := (label C c main).trans (joined C c main).numbering.symm

end Physical

end GI.LogSquared.Coordinates.Native
end
