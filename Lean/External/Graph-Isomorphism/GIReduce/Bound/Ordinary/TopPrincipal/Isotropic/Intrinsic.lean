module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.ProfilePlane

@[expose] public section

/-!
# Simultaneous lines over the native field

A chief step supplies the nontrivial minimal normal section required
to kill the scalar character. No extension of the native field is
needed, even in the case of a chief factor of exponent two.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.FiniteAlgebra GI.Vector.Affine.Frame
open scoped TensorProduct

open GI.ChiefStep

variable {K G U X : Type} [Field K] [Finite K] [Group G]
    [AddCommGroup U] [Module K U] [AddCommGroup X] [Module K X] [FiniteDimensional K X]
    {L H : Subgroup G} [L.Normal] [H.Normal]
    {ρ : LinearRight K G U} {f : End K X →ₐ[K] End K U}
    (A : ChiefSection.Action ρ L H f) (h : ChiefStep L H)

variable [Finite G] (ha : IsMulCommutative (sectionGroup L H))

include h ha in
theorem isotropic_plane_native : Nonempty (LineBasis (projectiveFour A.σ)) := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  obtain ⟨r,hr,hp⟩ := prime_exponent h ha
  have : Fact r.Prime := ⟨hr⟩
  have B : Chief A.τ r := ⟨isMulCommutative_iff.mp ha,hp,A.faithful,A.full⟩
  have : Nontrivial X := B.nontrivial
  let _ := FiniteDimensional.fintypeBasisIndex B.basis
  refine plane_by_profile A.σ B.basis r ?_ ?_ ?_ ?_
  · intro i j
    rw [B.basis_apply,B.basis_apply]
    exact B.rel i j
  · intro i
    rw [B.basis_apply]
    exact B.scalar_pow i
  · intro w hw i
    rw [B.basis_apply]
    exact profile_split A h B w hw i
  intro g i
  obtain ⟨j,c,hj⟩ :=
    reverse_normalization A.σ (ChiefSection.conjugation L H) A.normalized g i
  exact ⟨j,c,by rw [B.basis_apply,B.basis_apply]; exact hj⟩

end GI.Vector.Coordinates.Isotropic

