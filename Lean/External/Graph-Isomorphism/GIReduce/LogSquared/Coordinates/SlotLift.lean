module

public import GIReduce.LogSquared.Coordinates.SlotColumn
public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Stationary

@[expose] public section

/-! # A representative for the actual projective action in recovered coordinates -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Affine GI.FiniteAlgebra Module
namespace SlotFrame
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [DecidableEq P]

variable [Nontrivial N.V] (g : C.slotFix i)

def lift : RingAt C i :=
  ((C.activeImplementation_spec i g).2.choose : N.powerBase.K) •
    ((C.fixedAction i).act g).toLinearMap

theorem proportional : ∃ c : N.powerBase.Kˣ, ∀ v,
    lift C i g v = (c : N.powerBase.K) • (C.fixedAction i).act g v :=
  ⟨(C.activeImplementation_spec i g).2.choose,fun _ => rfl⟩

theorem lift_read : rep C i (lift C i g) = C.activeImplementation i g := by
  rw [← C.activeLift_read]
  exact congrArg (fun a : End N.powerBase.K N.V => a.restrictScalars (ZMod p))
    (map_smul (C.refinement.algebra (.inl i))
      ((C.activeImplementation_spec i g).2.choose : N.powerBase.K)
      ((C.fixedAction i).act g).toLinearMap)

def display := let _ := positive C i; ordered C i

def entry := LinearMap.toMatrixAlgEquiv (display C i) (lift C i g)

end SlotFrame

end GI.LogSquared.Coordinates.Native
end
