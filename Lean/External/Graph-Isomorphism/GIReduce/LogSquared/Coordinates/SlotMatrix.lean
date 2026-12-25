module

public import GIReduce.LogSquared.Coordinates.SlotFrame
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Lift
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Action

@[expose] public section

/-! # Actual prime-field basis of the moving endomorphism algebra -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.FiniteAlgebra Module
namespace SlotFrame
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [DecidableEq P]

abbrev RingAt := End N.powerBase.K (C.movingSpace i)

def rep : RingAt C i →ₗ[ZMod p] End (ZMod p) N.V :=
  (LinearMap.restrictScalarsₗ (ZMod p) N.powerBase.K N.V N.V (ZMod p)).comp
    ((C.refinement.algebra (.inl i)).toLinearMap.restrictScalars (ZMod p))

omit [DecidableEq P] in
theorem faithful : Function.Injective (rep C i) :=
  (show Function.Injective (LinearMap.restrictScalarsₗ (ZMod p) N.powerBase.K N.V N.V
    (ZMod p)) from LinearMap.restrictScalars_injective (ZMod p)).comp (C.refinement.injective _)

theorem range : rowSpan (ZMod p) (C.activeAlgebra i) = (rep C i).range := by
  ext A
  rw [C.activeAlgebra_iff]
  constructor
  · rintro ⟨_,⟨v,rfl⟩,rfl⟩
    exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨_,⟨v,rfl⟩,rfl⟩

abbrev frame := basis (rep C i) (faithful C i) N.coords.endomorphisms
  (C.activeAlgebra i) (range C i)

omit [DecidableEq P] in
theorem unit : rep C i 1 = 1 :=
  congrArg (fun a : End N.powerBase.K N.V => a.restrictScalars (ZMod p))
    (map_one (C.refinement.algebra (.inl i)))

omit [DecidableEq P] in
theorem mul (x y : RingAt C i) : rep C i (x*y) = rep C i x * rep C i y :=
  congrArg (fun a : End N.powerBase.K N.V => a.restrictScalars (ZMod p))
    (map_mul (C.refinement.algebra (.inl i)) x y)

end SlotFrame

end GI.LogSquared.Coordinates.Native
end
