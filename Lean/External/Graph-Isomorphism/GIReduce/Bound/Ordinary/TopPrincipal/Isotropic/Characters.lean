module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Chief
public import Mathlib.LinearAlgebra.Eigenspace.Pi

@[expose] public section

/-!
# The matrix basis and the order of the commutator scalars

The scalar commutators are the simultaneous eigencharacters of the
inverse conjugation action. They distinguish the projective lifts
because those lifts span the full matrix algebra. The resulting
independence gives a basis indexed by the entire chief factor.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic.Chief

open Module GI.FiniteAlgebra

variable {E V M : Type} [Field E] [AddCommGroup V] [Module E V] [Group M]
    {τ : ProjectiveRight E M V} {r : ℕ} (H : Chief τ r)

def phase (x y : M) : E := Classical.choose (H.rel x y)

theorem relation (x y : M) : Rel (lift τ x) (lift τ y) (lift τ x) (H.phase x y) :=
  Classical.choose_spec (H.rel x y)

theorem conjugation (x y : M) :
    τ.conjugation.act x (lift τ y) = H.phase x y • lift τ y := by
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (τ.act x).surjective v
  rw [τ.conjugation_apply, LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (show lift τ x * lift τ y = _ from H.relation x y) w

theorem eigen (x y : M) :
    τ.conjugation.act y⁻¹ (lift τ x) = H.phase x y • lift τ x := by
  apply (τ.conjugation.bijective y).injective
  rw [← τ.conjugation.act_mul, inv_mul_cancel, τ.conjugation.act_one, map_smul]
  apply LinearMap.ext
  intro v
  obtain ⟨w,rfl⟩ := (τ.act y).surjective v
  rw [LinearMap.smul_apply, τ.conjugation_apply, LinearEquiv.symm_apply_apply]
  exact DFunLike.congr_fun (show lift τ x * lift τ y = _ from H.relation x y) w

variable [Nontrivial V]

theorem distinct : Function.Injective H.phase := by
  intro x y hxy
  apply H.injective
  apply LinearMap.ext_on_range H.full
  intro z
  rw [H.conjugation, H.conjugation, hxy]

include H in
theorem linearIndependent : LinearIndependent E (lift τ) := by
  let T (x : M) := τ.conjugation.act x⁻¹
  have hc (i j : M) : Commute (T i) (T j) := by
    apply LinearMap.ext
    intro A
    simp only [mul_apply_eq_comp, T, ← τ.conjugation.act_mul]
    rw [H.abelian]
  have hi := End.independent_iInf_maxGenEigenspace_of_forall_mapsTo T
    (fun i j => End.mapsTo_maxGenEigenspace_of_comm (hc j i))
  refine (hi.comp H.distinct).linearIndependent _ ?_ (lift_ne τ)
  intro x
  refine (Submodule.mem_iInf _).mpr fun y => ?_
  exact End.eigenspace_le_maxGenEigenspace (End.mem_eigenspace_iff.mpr (H.eigen x y))

def basis : Basis M E (End E V) := Basis.mk H.linearIndependent H.full.ge

theorem basis_apply (x : M) : H.basis x = lift τ x := Basis.mk_apply _ _ _

end GI.Vector.Coordinates.Isotropic.Chief
