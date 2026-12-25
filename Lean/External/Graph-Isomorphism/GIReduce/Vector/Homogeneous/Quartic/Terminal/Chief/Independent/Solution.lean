module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Equations

@[expose] public section

/-!
# Existence and uniqueness of an independent action

The witness is the operator on the full tensor product pulled back to
the original coordinates. Every nonzero solution of the prime-field
system agrees with it up to one native field unit.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.FiniteAlgebra GI.Vector.Coordinates GI.Vector.Coordinates.Independent

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} (C : N.Chief) [DecidableEq P]
    (w : Route C.activePerm)

variable [Nontrivial N.V]

def independentLift : N.V ≃ₗ[N.powerBase.K] N.V :=
  (w.extend C.otherSlots).native C.refinement.system

theorem independentLift_solves :
    C.independentEquations w ((C.independentLift w).toLinearMap.restrictScalars (ZMod p)) :=
  (C.independent_native w _).mpr ((w.extend C.otherSlots).native_solves C.refinement.system)

theorem independent_nonzero :
    ∃ T : End (ZMod p) N.V, T ≠ 0 ∧ C.independentEquations w T := by
  refine ⟨_,?_,C.independentLift_solves w⟩
  intro e
  exact (w.extend C.otherSlots).native_nonzero C.refinement.system
    (LinearMap.ext fun v => LinearMap.congr_fun e v)

theorem independent_proportional (T : End (ZMod p) N.V) (hn : T ≠ 0)
    (h : C.independentEquations w T) :
    ∃ c : N.powerBase.Kˣ, ∀ v, T v = (c : N.powerBase.K) • C.independentLift w v :=
  (w.extend C.otherSlots).native_proportional C.refinement.system h.linear
    (h.nonzero hn) ((C.independent_native w h.linear).mp h)

omit [DecidableEq P] in
theorem independentLift_extend (v : N.V) :
    (TensorProduct.lid N.powerBase.K N.V).symm (C.independentLift w v) =
      (w.extend C.otherSlots).operator (C.refined N.powerBase.K)
        ((TensorProduct.lid N.powerBase.K N.V).symm v) :=
  (w.extend C.otherSlots).native_apply C.refinement.system v

end GI.Vector.Affine.Frame.Chief

