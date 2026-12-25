module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Independent.Solution

@[expose] public section

/-!
# Every nonzero solution acts by a native linear equivalence

The forward map is definitionally the matrix under consideration.
The independent product is needed only for the proof of bijectivity.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open Module GI.Vector.Coordinates.Independent

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0,0} p P d} {C : N.Chief} [DecidableEq P]
    {w : Route C.activePerm} {T : End (ZMod p) N.V}

theorem independentEquations.bijective (h : C.independentEquations w T) (hn : T ≠ 0) :
    Function.Bijective h.linear := by
  let := C.nontrivial
  obtain ⟨c,hc⟩ := C.independent_proportional w T hn h
  let e := (C.independentLift w).trans (LinearEquiv.smulOfUnit c)
  have hf : ⇑h.linear = ⇑e := funext hc
  rw [hf]
  exact e.bijective

def independentEquations.equiv (h : C.independentEquations w T) (hn : T ≠ 0) :
    N.V ≃ₗ[N.powerBase.K] N.V :=
  LinearEquiv.ofBijective h.linear (h.bijective hn)

theorem independentEquations.equiv_apply (h : C.independentEquations w T) (hn : T ≠ 0)
    (v : N.V) : h.equiv hn v = T v := rfl

end GI.Vector.Affine.Frame.Chief
