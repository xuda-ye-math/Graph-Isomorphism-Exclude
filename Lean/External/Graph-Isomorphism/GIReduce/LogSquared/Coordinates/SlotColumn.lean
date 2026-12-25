module

public import GIReduce.LogSquared.Coordinates.SlotMatrix
public import GIReduce.Bound.Ordinary.TopPrincipal.Chief.Scalars

@[expose] public section

/-! # The local operator basis and its rank-one column -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.FiniteAlgebra Module
namespace SlotFrame
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [DecidableEq P]

open Corners

omit [DecidableEq P] in
theorem scale (x : RingAt C i) (a : N.powerBase.K) :
    rep C i (a • x) = (C.scalars.symm a).val * rep C i x := by
  apply LinearMap.ext
  intro v
  change C.refinement.algebra (.inl i) (a • x) v =
    (C.scalars.symm a).val (C.refinement.algebra (.inl i) x v)
  rw [map_smul,LinearMap.smul_apply,← C.scalars_apply,C.scalars.apply_symm_apply]

omit [DecidableEq P] in
theorem dim : finrank N.powerBase.K (C.movingSpace i) = C.activeDegree i := by
  rw [finrank_pi,Fintype.card_fin]

omit [DecidableEq P] in
theorem positive : Nontrivial (C.movingSpace i) :=
  finrank_pos_iff.mp (by rw [dim]; exact (by decide : 0 < 2).trans_le (C.refinement_degree i).1)

variable [Nontrivial (C.movingSpace i)]
abbrev projector := Slice.primitive (Coordinates.fromBasis (frame C i))

def column : (projector C i).Column :=
  let hv := exists_ne (0 : (projector C i).U)
  ⟨hv.choose,hv.choose_spec,Slice.primitive_rank _⟩

abbrev ordered := (column C i).orderedBasis (Coordinates.fromBasis (frame C i))

end SlotFrame

end GI.LogSquared.Coordinates.Native
end
