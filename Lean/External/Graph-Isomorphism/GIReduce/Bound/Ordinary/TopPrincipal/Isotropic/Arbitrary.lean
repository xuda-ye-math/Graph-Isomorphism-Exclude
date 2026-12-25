module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Intrinsic

@[expose] public section

/-!
# Scalar extension with no divisibility condition

The vanishing character identity is an identity over the native
field and hence remains true under every field homomorphism.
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

variable {E W : Type} [Field E] [Finite E] [Algebra K E]
    [AddCommGroup W] [Module E W]

include h in
theorem profile_split_over {r : ℕ} [Fact r.Prime] (B : Chief A.τ r)
    (t : (E ⊗[K] X) ≃ₗ[E] W)
    (w : Profile) (hw : r ∣ w.dot w) (x : sectionGroup L H) :
    w.op (change t (lift A.τ x)) ^ (Nat.card E - 1) = 1 := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  choose a ha using B.scalar_order
  have hv : (a x : K) ^ w.weight = 1 := by
    rw [← Units.val_pow_eq_pow_val,character_vanishes A h B a ha w hw x,Units.val_one]
  have hd : Nat.card K - 1 ∣ Nat.card E - 1 := by
    rw [Module.natCard_eq_pow_finrank (K := K) (V := E)]
    simpa only [pow_one] using Nat.pow_sub_one_dvd_pow_sub_one (Nat.card K) (one_dvd (finrank K E))
  have he :
      change t (lift A.τ x) ^ (Nat.card K - 1) =
      algebraMap K E (a x : K) • (1 : End E W) := by
    rw [← change_pow,ha,change_smul,change_one]
  obtain ⟨k,hk⟩ := hd
  rw [hk,pow_mul,w.op_scalar_power he,← map_pow,hv,map_one,one_smul,one_pow]

variable [Finite G] (ha : IsMulCommutative (sectionGroup L H))

include h ha A in
theorem isotropic_plane_over (σ' : ProjectiveRight E G W)
    (t : (E ⊗[K] X) ≃ₗ[E] W)
    (he : ∀ g, ∃ a : Eˣ, ∀ v,
      σ'.act g (t v) = (a : E) • t ((A.σ.act g).baseChange K E X X v)) :
    Nonempty (LineBasis (projectiveFour σ')) := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  obtain ⟨r,hr,hp⟩ := prime_exponent h ha
  have : Fact r.Prime := ⟨hr⟩
  have B : Chief A.τ r := ⟨isMulCommutative_iff.mp ha,hp,A.faithful,A.full⟩
  have : Nontrivial X := B.nontrivial
  have : FiniteDimensional E W := Module.Finite.equiv t
  have : Nontrivial W := finrank_pos_iff.mp (by
    rw [← t.finrank_eq,finrank_baseChange]
    exact finrank_pos)
  let _ := FiniteDimensional.fintypeBasisIndex B.basis
  refine plane_by_profile σ' (matrixBasis t B.basis) r ?_ ?_ ?_ ?_
  · intro i j
    rw [matrixBasis_apply,matrixBasis_apply,B.basis_apply,B.basis_apply]
    exact ⟨_,(B.relation i j).extend t⟩
  · intro i
    obtain ⟨c,hc⟩ := B.scalar_pow i
    refine ⟨Units.map (algebraMap K E).toMonoidHom c,?_⟩
    rw [matrixBasis_apply,B.basis_apply,← change_pow,hc,change_smul,change_one]
    rfl
  · intro w hw i
    rw [matrixBasis_apply,B.basis_apply]
    exact profile_split_over A h B t w hw i
  intro g i
  obtain ⟨a,ha⟩ := he g
  obtain ⟨j,c,hj⟩ :=
    reverse_normalization A.σ (ChiefSection.conjugation L H) A.normalized g i
  refine ⟨j,algebraMap K E c,?_⟩
  change Rel _ (lift σ' g) _ _
  rw [matrixBasis_apply,matrixBasis_apply,B.basis_apply,B.basis_apply,
    proportional A.σ σ' t g ha]
  exact (hj.extend t).scale _

end GI.Vector.Coordinates.Isotropic

