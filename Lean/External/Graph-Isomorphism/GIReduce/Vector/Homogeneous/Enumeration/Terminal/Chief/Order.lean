module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Grids
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Partition

@[expose] public section

/-!
# Explicit order of the mixed chart

Uncurrying the four subset indices and the spectral index list gives
a bijection onto the scheme's labels. The machine uses the digit list,
so the arbitrary finite-type numbering cancels from every lookup.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

variable (C) (main : GI.CFSG.Factors)

abbrev DigitRow := ∀ x, Fin (C.radix main x)

def readDigits : C.DigitRow main ≃ (C.jointFamily main).I where
  toFun a
    | .inl i => fun k => (C.activeDigit main i).key (a (.inl (i,k)))
    | .inr j => C.lineKeys j (a (.inr j))
  invFun b
    | .inl (i,k) => (C.activeDigit main i).key.symm (b (.inl i) k)
    | .inr j => (C.lineKeys j).symm (b (.inr j))
  left_inv a := by
    funext x
    rcases x with ⟨i,k⟩ | j
    · exact (C.activeDigit main i).key.symm_apply_apply _
    · exact (C.lineKeys j).symm_apply_apply _
  right_inv b := by
    funext x
    change C.activeSlots ⊕ C.otherSlots at x
    cases x with
    | inl i => exact funext fun _ => (C.activeDigit main i).key.apply_symm_apply _
    | inr j => exact (C.lineKeys j).apply_symm_apply _

abbrev jointLabel := (C.jointRows_spec main).orderEquiv.trans (C.readDigits main)

abbrev jointOrder := (C.jointLabel main).trans (C.jointFamily main).numbering.symm

abbrev orderedChart := (C.jointChart main).reordered (C.jointOrder main)

abbrev atRow (r : Fin (C.jointRows main).length) : C.AtomRow := ⟨main,C.jointOrder main r⟩

theorem atRow_label (r : Fin (C.jointRows main).length) :
    (C.atRow main r).label = C.jointLabel main r :=
  (C.jointFamily main).numbering.apply_symm_apply _

theorem ordered_relative : N.action.left.ker ≤ (C.orderedChart main).labels.toPerm.ker := by
  intro g hg
  apply Perm.ext
  intro r
  apply (C.jointOrder main).injective
  exact ((C.jointChart main).reordered_act (C.jointOrder main) r g⁻¹).trans
    (DFunLike.congr_fun (MonoidHom.mem_ker.mp (C.joint_relative main hg)) _)

theorem ordered_image (r s : Fin (C.jointRows main).length) (g : N.G) :
    (C.orderedChart main).labels.toPerm g r = s ↔
      (C.jointFamily main).labels.act (C.jointLabel main r) g⁻¹ = C.jointLabel main s := by
  let A := C.jointFamily main
  refine ((C.jointChart main).reordered_test (C.jointOrder main) r s g⁻¹).trans ?_
  refine A.numbering.injective.eq_iff.symm.trans ?_
  have hr : A.numbering (C.jointOrder main r) = C.jointLabel main r := C.atRow_label main r
  have hs : A.numbering (C.jointOrder main s) = C.jointLabel main s := C.atRow_label main s
  erw [A.relabel_eq A.numbering (C.jointOrder main r) g⁻¹,hr,hs]

end GI.Vector.Affine.Frame.Chief

end
