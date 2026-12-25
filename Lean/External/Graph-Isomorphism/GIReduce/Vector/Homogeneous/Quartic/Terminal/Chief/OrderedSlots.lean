module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Effective.Index
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Displayed

@[expose] public section

/-!
# The prescribed basis on every label

The slots are processed in the given order. Each column is the tensor
of the selected slot basis vectors. The entries of its image use the
same list on both axes, with the input slot read at the permuted index.
The empty product gives a single column.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decomposition.Scheme

open GI.FiniteAlgebra Module Decompose.Effective
open scoped TensorProduct

variable {F U G : Type} [Field F] [AddCommGroup U] [Module F U] [Group G]
    {ρ : LinearRight F G U} {D : Decomposition ρ} (S : D.Scheme)

structure OrderedSlots where
  slots : List D.X
  listing : Listing slots
  width : S.family.I → D.X → ℕ
  [positive : ∀ j x, NeZero (width j x)]
  basis : ∀ j x, Basis (Fin (width j x)) F (S.Slot j x)

attribute [instance] OrderedSlots.positive

namespace OrderedSlots

variable {S} (B : S.OrderedSlots) (j : S.family.I)

abbrev columns := indices (B.width j) B.slots

theorem listed : Listing (B.columns j) :=
  indices_listing _ B.listing

def index : Fin (B.columns j).length ≃ (∀ x, Fin (B.width j x)) :=
  Equiv.ofBijective (B.columns j).get
    ⟨fun _ _ h => (B.listed j).nodup.get_inj_iff.mp h,
      fun f => List.mem_iff_get.mp ((B.listed j).full f)⟩

def labels : S.family.LabelBases := fun a =>
  ⟨(B.columns a).length, (Basis.piTensorProduct (B.basis a)).reindex (B.index a).symm⟩

theorem width_eq : (B.labels j).1 = ∏ x, B.width j x := by
  change (B.columns j).length = _
  rw [columns, indices_length _ _ B.listing.nodup, B.listing.univ]

theorem vector (i : Fin (B.columns j).length) :
    (B.labels j).2 i = PiTensorProduct.tprod F
      (fun x => B.basis j x ((B.columns j).get i x)) := by
  exact (Basis.reindex_apply (Basis.piTensorProduct (B.basis j)) (B.index j).symm i).trans
    (Basis.piTensorProduct_apply (B.basis j) ((B.columns j).get i))

theorem matrix {H : Type} [Group H] (M : TensorMotion F (S.Slot j) H)
    (g : H) (r s : Fin (B.columns j).length) :
    (B.labels j).2.repr (M.operator g ((B.labels j).2 s)) r =
      ∏ x, M.localMatrix (B.basis j) g x ((B.columns j).get r x)
        ((B.columns j).get s (M.π g x)) :=
  M.numberedEntry_eq (B.basis j) g (B.index j).symm r s

end OrderedSlots
end GI.Vector.Coordinates.Decomposition.Scheme
