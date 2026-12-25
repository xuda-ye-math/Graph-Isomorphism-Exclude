module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Lift
public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Coordinates
public import GIReduce.Bound.Ordinary.TopPrincipal.ChiefSection.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

@[expose] public section

/-!
# Simultaneous lines for an abelian chief step

A simple quotient of the abelian minimal normal section has prime
order. Its conjugate kernels have trivial intersection, so this prime
kills the whole section. The natural projective section and the
comparison of working-field lifts now give the desired line basis.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.FiniteAlgebra GI.ChiefStep
open scoped TensorProduct

variable {K E G U X W : Type} [Field K] [Field E] [Algebra K E] [Group G] [Finite G]
    [AddCommGroup U] [Module K U]
    [AddCommGroup X] [Module K X] [AddCommGroup W] [Module E W]
    {L H : Subgroup G} [L.Normal] [H.Normal]
    {ρ : LinearRight K G U} {f : End K X →ₐ[K] End K U}

omit [Finite G] in
theorem one_lines (σ : ProjectiveRight E G W) (hd : finrank E W = 1) :
    Nonempty (LineBasis (projectiveFour σ)) := by
  let D := GI.Vector.Affine.Frame.FourthPower.Space E W
  have h : finrank E D = 1 := by
    rw [show finrank E D = finrank E W ^ 4 from GI.Vector.Affine.Frame.FourthPower.dimension E W,
      hd, one_pow]
  have : FiniteDimensional E D := Module.finite_of_finrank_pos (h.symm ▸ Nat.one_pos)
  let b := finBasis E D
  refine ⟨⟨_,b,fun g i => ?_⟩⟩
  obtain ⟨c,hc⟩ := (finrank_eq_one_iff_of_ne_zero' (b i) (b.ne_zero i)).mp h
    ((projectiveFour σ).act g (b i))
  have hne : c ≠ 0 := by
    intro hz
    rw [hz, zero_smul] at hc
    exact b.ne_zero i ((projectiveFour σ).act g |>.injective (hc.symm.trans (map_zero _).symm))
  exact ⟨i, Units.mk0 c hne, hc.symm⟩

theorem prime_exponent (h : ChiefStep L H) (ha : IsMulCommutative (sectionGroup L H)) :
    ∃ r : ℕ, r.Prime ∧ ∀ x : sectionGroup L H, x^r = 1 := by
  let _ := section_normal (B := L) (U := H)
  have hm := h.section_minimal
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr hm.nontrivial
  obtain ⟨N,_,hs⟩ := exists_simple_quotient (sectionGroup L H)
  let q := QuotientGroup.mk' N
  have hq := QuotientGroup.mk'_surjective N
  have : IsMulCommutative (sectionGroup L H ⧸ N) := hq.isMulCommutative
  have hp := Group.is_simple_iff_prime_card.mp hs
  refine ⟨_,hp,fun x => hm.separates q hq _ ?_⟩
  intro g
  rw [map_pow, map_pow, pow_card_eq_one']

theorem isotropic_plane [Finite K] [Finite E] [FiniteDimensional K X]
    (A : ChiefSection.Action ρ L H f)
    (h : ChiefStep L H) (ha : IsMulCommutative (sectionGroup L H))
    (hd : finrank K X ∣ finrank K E)
    (σ' : ProjectiveRight E G W) (t : (E ⊗[K] X) ≃ₗ[E] W)
    (he : ∀ g, ∃ a : Eˣ, ∀ v,
      σ'.act g (t v) = (a : E) • t ((A.σ.act g).baseChange K E X X v)) :
    Nonempty (LineBasis (projectiveFour σ')) := by
  let _ := section_normal (B := L) (U := H)
  have : Nontrivial (sectionGroup L H) :=
    (sectionGroup L H).nontrivial_iff_ne_bot.mpr h.section_minimal.nontrivial
  obtain ⟨r,hr,hp⟩ := prime_exponent h ha
  have : Fact r.Prime := ⟨hr⟩
  have B : Chief A.τ r := ⟨isMulCommutative_iff.mp ha, hp, A.faithful, A.full⟩
  exact B.lines A.σ (ChiefSection.conjugation L H) A.normalized (B.dimension_dvd.trans hd) σ' t he

end GI.Vector.Coordinates.Isotropic
