module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Partition

@[expose] public section

/-!
# Size of the mixed slots in a numbered row

The dimension product for the original refinement bounds every
subfamily of the active slots. Each of the four sets in a row uses
the dimension of its own original simple slot.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Source.Atoms GI.FiniteAlgebra Equiv Module
open GI.Faithful.Ordinary.Elementary.Completion.Ticket

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} [DecidableEq P] [Nontrivial N.V] {C : N.Chief}

omit [DecidableEq P] in
theorem active_dimension (B : Type) [Fintype B] (f : B ↪ C.activeSlots) :
    ∏ j, C.refinement.dim (.inl (f j)) ≤ N.dimension := by
  let ι : B → C.activeSlots ⊕ C.otherSlots := fun i => .inl (f i)
  have hi : Function.Injective ι := Sum.inl_injective.comp f.injective
  have h := Finset.prod_dvd_prod_of_subset (Finset.univ.image ι) Finset.univ
    C.refinement.dim (Finset.subset_univ _)
  rw [Finset.prod_image hi.injOn] at h
  have hw := C.refinement.system.dimensions
  simp only [finrank_pi,Fintype.card_fin] at hw
  apply le_trans (b := finrank N.powerBase.K N.V)
  · apply Nat.le_of_dvd finrank_pos
    rw [hw]
    exact h
  rw [N.powerBase_dimension (N.commutant_field C.simple C.positive)]
  exact N.action.weight_le.trans_eq N.dimension_eq.symm

omit [DecidableEq P] in
theorem active_count (C : N.Chief) : 2 ^ Fintype.card C.activeSlots ≤ N.dimension ^ 2 :=
  C.active_cap.trans <| (N.action.weight_le.trans_eq N.dimension_eq.symm).trans
    (Nat.le_self_pow (by decide) _)

namespace AtomRow

variable (z : C.AtomRow)

abbrev costDim (j : z.Big) := C.refinement.dim (.inl j.val)

theorem costDim_prod : ∏ j, z.costDim j ≤ N.dimension :=
  active_dimension z.Big ⟨Subtype.val,Subtype.val_injective⟩

theorem retained (j : z.Big) (k : Fin 4) :
    2 ^ (z.labels j k).card ≤ z.costDim j ^ 32 := by
  have h := (C.simpleSlots z.main).retained z.simpleLabel j.val (z.compressed j) k
  rw [finrank_pi,Fintype.card_fin] at h
  exact h

end AtomRow
end GI.Vector.Affine.Frame.Chief

end
