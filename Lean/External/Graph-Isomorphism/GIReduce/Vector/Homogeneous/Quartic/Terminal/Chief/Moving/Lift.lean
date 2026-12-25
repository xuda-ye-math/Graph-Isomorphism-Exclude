module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Fixed
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Rows
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Solutions

@[expose] public section

/-!
# The active lift in the original representation

The machine selects a matrix from the ordered prime-field centralizer.
Its native interpretation agrees with the slot action used in the
working table up to one nonzero scalar. No matrix units or chosen
tensor coordinates are supplied as inputs.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates Decompose.Effective
open GI.Height.Compute GI.Abelian.Heavy.Compute

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]

open ChiefSection.Action

variable (x : C.activeSlots)

abbrev activeDegree : ℕ := C.refinement.dim (.inl x)

theorem activeAlgebra_rank :
    finrank (ZMod p) (rowSpan (ZMod p) (C.activeAlgebra x)) =
      N.scalarDegree * C.activeDegree x ^ 2 := by
  let f := LinearMap.restrictScalarsₗ (ZMod p) N.powerBase.K N.V N.V (ZMod p)
  let g := f.comp ((C.refinement.algebra (.inl x)).toLinearMap.restrictScalars (ZMod p))
  have hg : Function.Injective g :=
    (show Function.Injective f from LinearMap.restrictScalars_injective (ZMod p)).comp
      (C.refinement.injective _)
  have he : rowSpan (ZMod p) (C.activeAlgebra x) = g.range := by
    ext A
    rw [C.activeAlgebra_iff]
    constructor
    · rintro ⟨_,⟨v,rfl⟩,rfl⟩
      exact ⟨v,rfl⟩
    · rintro ⟨v,rfl⟩
      exact ⟨_,⟨v,rfl⟩,rfl⟩
  rw [he,LinearMap.finrank_range_of_inj hg,← finrank_mul_finrank (ZMod p) N.powerBase.K,
    Module.finrank_linearMap,finrank_pi,Fintype.card_fin,finrank_eq_card_basis C.scalarBasis,
    Fintype.card_fin,sq]

variable [Nontrivial N.V]

abbrev activeMotion :=
  (Join.moving (π := C.activePerm) (C.refined N.powerBase.K)).slotAction x

variable (g : SlotOrbit.Fix C.activePerm x)

omit [DecidableEq P] in
theorem activeMotion_realizes (A : End N.powerBase.K (Fin (C.activeDegree x) → N.powerBase.K)) :
    C.refinement.algebra (.inl x) (((C.activeMotion x).act g).conj A) =
      N.powerBase.representation.onEnd.act g.val (C.refinement.algebra (.inl x) A) :=
  Join.active_realizes (π := C.activePerm) C.refinement.system x g A

def activeImplementation :=
  selected N.action g.val (C.activeAlgebra x) N.coords.endomorphisms

abbrev activeOperator :=
  C.refinement.algebra (.inl x) ((C.activeMotion x).act g).toLinearMap

theorem activeImplementation_spec :
    C.activeImplementation x g ≠ 0 ∧
    ∃ c : N.powerBase.Kˣ,
      ((c : N.powerBase.K) • C.activeOperator x g).restrictScalars (ZMod p) =
        C.activeImplementation x g := by
  have : NeZero (C.activeDegree x) := ⟨((by decide : 0 < 2).trans_le
    (C.refinement_degree x).1).ne'⟩
  apply displayed_selected N.action g.val (C.activeAlgebra x)
    (C.refinement.algebra (.inl x)) (C.activeAlgebra_iff x) ((C.activeMotion x).act g) _
    (C.refinement.injective _) N.coords.endomorphisms
  intro A
  rw [C.activeMotion_realizes]
  rfl

def activeLift : End N.powerBase.K N.V :=
  ((C.activeImplementation_spec x g).2.choose : N.powerBase.K) • C.activeOperator x g

theorem activeLift_read :
    (C.activeLift x g).restrictScalars (ZMod p) = C.activeImplementation x g :=
  (C.activeImplementation_spec x g).2.choose_spec

theorem activeLift_spec :
    ∃ c : N.powerBase.Kˣ, C.activeLift x g =
      (c : N.powerBase.K) • C.refinement.algebra (.inl x)
        ((C.activeMotion x).act g).toLinearMap :=
  ⟨_,rfl⟩

end GI.Vector.Affine.Frame.Chief

