module

public import GITheory.Abelian.Types.Product

@[expose] public section

/-!
# Composition bounds on the denoted groups

The frame bounds the actual linear image. No class bound on the old
permutation cover is needed to bound the individual component images,
the joint homogeneous groups or the independent enlargement.
-/

namespace GI.Abelian.Types.Projection

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V Q : Type*} [Field F] [Group G] [Group Q]
    [AddCommGroup V] [Module F V] {H : Subgroup G} [H.Normal]
    (p : Projection H Q) (ρ : LinearRight F G V)

omit [H.Normal] in
theorem factor_section (a : Index ρ H) : IsSection ρ.left.range (Factor a) := by
  let τ := ρ.left.rangeRestrict.comp H.subtype
  have hk : τ.ker ≤ (component a).left.rangeRestrict.ker := by
    rw [MonoidHom.ker_rangeRestrict]
    intro g hg
    have he : ρ.left g.val = 1 :=
      congrArg Subtype.val (show τ g = 1 from MonoidHom.mem_ker.mp hg)
    have hf : ρ.left g.val⁻¹ = 1 := by rw [map_inv,he,inv_one]
    apply (restrict_kernel (part_stable a) g).mpr
    intro v _
    have h := DFunLike.congr_fun hf v
    rwa [ρ.left_apply,inv_inv] at h
  obtain ⟨f,ho,_⟩ := Simple.descend_range τ _ (component a).left.rangeRestrict_surjective hk
  exact ⟨τ.range,f,ho⟩

variable {d : ℕ} (hQ : GammaHat d Q) (hρ : GammaHat d ρ.left.range)

include p hQ in
theorem quotient_class : GammaHat d (G ⧸ H) :=
  GammaHat.of_injective (QuotientGroup.lift H p.π p.kernel.ge)
    ((QuotientGroup.injective_lift_iff _ _ _).mpr p.kernel.symm) hQ

variable [Finite V]

omit [Finite V] in
include p hQ hρ in
theorem joint_class (a : Index ρ H) : GammaHat d (Local a) := by
  obtain ⟨e⟩ := kernel_iso a
  exact GammaHat.extension (read a) (GammaHat.of_injective e.toMonoidHom e.injective
    (hρ.section_of (factor_section ρ a))) ((p.quotient_class hQ).subgroup (Top a))

include hQ hρ in
theorem enlarged_class : GammaHat d (p.enlarged ρ) := by
  have := finite_index ρ H
  exact GammaHat.extension (p.top ρ)
    (GammaHat.of_injective (p.coordinates ρ) (p.coordinates_injective ρ)
      (GammaHat.pi fun a => hρ.section_of (factor_section ρ a))) hQ

end GI.Abelian.Types.Projection
