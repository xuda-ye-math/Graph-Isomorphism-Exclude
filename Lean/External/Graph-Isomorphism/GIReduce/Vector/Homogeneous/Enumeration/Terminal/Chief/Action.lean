module

public import GIReduce.Vector.Homogeneous.Enumeration.Terminal.Chief.Motion

@[expose] public section

/-!
# The native simple action on each moving slot

The matrix factor is absolutely irreducible and projectively faithful.
Its intertwiner is the lift of the very same refinement used to compute
the line coordinates. Extending the scalars to the ground field changes
that lift only by a scalar, which cancels from the intertwining relation.
-/

noncomputable section

namespace GI.Vector.Affine.Frame.Chief

open GI.Vector.Coordinates GI.Vector.Coordinates.ChiefSection GI.FiniteAlgebra Module
open scoped TensorProduct

variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief)

abbrev movingSpace (i : C.activeSlots) := Fin (C.refinement.dim (.inl i)) → N.powerBase.K

abbrev movingAction (i : C.activeSlots) :
    ProjectiveRight N.powerBase.K (C.movingType i) (C.movingSpace i) :=
  (C.simpleFactor i.1.val i.2).action

theorem movingFull (i : C.activeSlots) :
    Submodule.span N.powerBase.K (Set.range fun t => ((C.movingAction i).act t).toLinearMap) = ⊤ :=
  (C.simpleFactor i.1.val i.2).full

theorem movingSimple (i : C.activeSlots) (U : Submodule N.powerBase.K (C.movingSpace i))
    (hU : ∀ t, ∀ v ∈ U, (C.movingAction i).act t v ∈ U) : U = ⊥ ∨ U = ⊤ :=
  Normalized.simple_of_span _ (C.movingFull i) U hU

theorem movingFaithful (i : C.activeSlots) (t : C.movingType i)
    (h : ∃ c : N.powerBase.Kˣ, ∀ v, (C.movingAction i).act t v = (c : N.powerBase.K) • v) :
    t = 1 :=
  let B := C.simpleFactor i.1.val i.2
  pull_faithful (Power.coordinate (C.powerAction i.1.val) i.2) B.sub B.action B.apply
    (Power.single_faithful _ (C.power_faithful i.1.val) i.2) t h

theorem movingSingle (g : N.G) (i : C.activeSlots) (t : C.movingType i) :
    C.activeSeries.action i.1.val g (Pi.mulSingle i.2 t) =
      Pi.mulSingle (C.activePerm g i).2 (C.movingAt g i _ rfl t) :=
  Power.single_eq ((GI.Simple.moves_factorPerm _ i.2 _).mp (Power.single_in _ _))

theorem nativeFactor (g : N.G) (i : C.activeSlots) (t : C.movingType i) :
    ∃ c : N.powerBase.Kˣ,
      (C.refinement.moving.lift g i).conj
        (((C.movingAction (C.activePerm g i)).act (C.movingAt g i _ rfl t)).toLinearMap) =
        (c : N.powerBase.K) • ((C.movingAction i).act t).toLinearMap := by
  obtain ⟨c,hc⟩ := C.power_normalized i.1.val g
    (C.activeSeries.action i.1.val g (Pi.mulSingle i.2 t))
  rw [map_inv,MulAut.inv_apply_self,C.movingSingle] at hc
  refine ⟨c,(C.simpleFactor i.1.val i.2).inj ?_⟩
  refine (C.refinement.realizes g i.1 i.2 _).trans ?_
  change (C.nativeSystem.lift g i.1.val.val).conj
      ((C.simpleFactor i.1.val (C.activePerm g i).2).sub
        (((C.movingAction (C.activePerm g i)).act (C.movingAt g i _ rfl t)).toLinearMap)) = _
  unfold movingAction
  erw [map_smul, Power.MatrixFactor.apply, Power.MatrixFactor.apply]
  exact hc

private theorem sameField {K : Type} [Field K] (n : ℕ) (v : Fin n → K) :
    Isotropic.e K K n ((1 : K) ⊗ₜ[K] v) = v := by
  ext i
  simp

variable [Nontrivial N.V]

abbrev movingSystem := Join.moving (π := C.activePerm) (C.refined N.powerBase.K)

theorem sameLift (g : N.G) (i : C.activeSlots) :
    ∃ c : N.powerBase.Kˣ, ∀ v, C.movingSystem.lift g i v =
      (c : N.powerBase.K) • C.refinement.moving.lift g i v := by
  obtain ⟨c,hc⟩ := C.refinement.system.change_lift N.powerBase.K g (.inl i)
  refine ⟨c,fun v => ?_⟩
  have h := hc ((1 : N.powerBase.K) ⊗ₜ[N.powerBase.K] v)
  erw [sameField, LinearEquiv.baseChange_tmul, sameField] at h
  exact h

theorem movingFactor (g : N.G) (i : C.activeSlots) (t : C.movingType i) :
    ∃ c : N.powerBase.Kˣ, ∀ v,
      C.movingSystem.lift g i ((C.movingAction (C.activePerm g i)).act (C.movingAt g i _ rfl t) v) =
        (c : N.powerBase.K) • (C.movingAction i).act t (C.movingSystem.lift g i v) := by
  obtain ⟨c,hc⟩ := C.nativeFactor g i t
  obtain ⟨a,ha⟩ := C.sameLift g i
  refine ⟨c,fun v => ?_⟩
  have h := LinearMap.congr_fun hc (C.refinement.moving.lift g i v)
  erw [LinearEquiv.conj_apply_apply,LinearEquiv.symm_apply_apply] at h
  erw [ha,ha,map_smul,smul_comm (c : N.powerBase.K)]
  exact congrArg ((a : N.powerBase.K) • ·) h

end GI.Vector.Affine.Frame.Chief

end
