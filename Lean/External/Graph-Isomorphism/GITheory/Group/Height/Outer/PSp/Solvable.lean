module

public import GITheory.Group.Height.Outer.PSp.Quotient.Cover
public import GITheory.Group.Height.Outer.PSp.Quotient.Pair
public import GITheory.Group.Height.Outer.PSp.Recognize.Final
public import GITheory.Group.Height.Outer.PSL.Solvable

@[expose] public section

/-!
# Outer automorphisms of the projective symplectic family

Outside rank two in characteristic two all automorphisms preserve the
transvections and the outer group is abelian. In the exceptional case
the transvection-preserving subgroup has index at most two. Thus the
outer group is metabelian uniformly, including the rank-one overlap.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic GI.Simple

theorem outer_abelian {F E T : Type*} [Field F] [Field E] [Algebra F E]
    [Finite F] [Finite E] [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
    {ℓ : E →ₗ[F] F} (hℓ : ℓ 1 = 1) (q : Sp ℓ →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Sp ℓ)) (hn : 2 ≤ Module.finrank F E)
    (hex : ¬ ((2 : F) = 0 ∧ Module.finrank F E = 2)) :
    IsMulCommutative (Outer T) := by
  let _ := Module.Finite.of_finite (R := F) (M := E)
  have h (a : MulAut T) (v : E × E) (c : F) :
      ∃ w d, a (q (scaled ℓ v c)) = q (scaled ℓ w d) :=
    (Recognize.image q hℓ hq hk a v c).resolve_right fun he => hex ⟨he.1,he.2.1⟩
  apply isMulCommutative_iff.mpr
  intro x y
  obtain ⟨a,rfl⟩ := QuotientGroup.mk'_surjective (inner T) x
  obtain ⟨b,rfl⟩ := QuotientGroup.mk'_surjective (inner T) y
  rw [← commutatorElement_eq_one_iff_mul_comm,← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (commutator_inner hℓ q hq hk hn a b (h a) (h b))

end GI.Height.OuterBudget.Symp

namespace GI.Simple

open GI.Height.OuterBudget.Symp

universe v

variable {T : Type*} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem ProjectiveSymplectic.outer_derived (h : ProjectiveSymplectic.{_,v} T) :
    Subgroup.derivedSeries (Outer T) 2 = ⊥ := by
  rcases h.linear_or_cover with hl|⟨F,E,_,_,_,_,_,ℓ,q,hℓ,hq,hk,hn⟩
  · exact hl.outer_derived
  let _ := Module.Finite.of_finite (R := F) (M := E)
  obtain ⟨U,hu,hr⟩ := recognize hℓ q hq hk
  exact metabelian_of_recognition hℓ q hq hk hn U hu hr

theorem ProjectiveSymplectic.outer_solvable (h : ProjectiveSymplectic.{_,v} T) :
    Group.IsSolvable (Outer T) := (Group.isSolvable_def _).mpr ⟨2,h.outer_derived⟩

end GI.Simple

namespace GI.Height.OuterBudget

open GI.Simple

universe v

variable {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]

theorem Fits.of_symplectic (h : ProjectiveSymplectic.{0,v} T) : Fits T 2 :=
  Fits.of_derived h.outer_derived

theorem Low.of_symplectic (h : ProjectiveSymplectic.{0,v} T) : Low T :=
  ⟨2,(show 2^2 ≤ 256*2^64 by decide).trans
    (Nat.mul_le_mul_left _ (le_max_left _ _)),Fits.of_symplectic h⟩

theorem Estimates.of_non_symplectic (main : ExplicitClassification.{0})
    (h : ∀ (S : Type) [Group S] [Finite S] [IsSimpleGroup S] [Group.IsPerfect S],
      ¬ 5 ≤ letters S → 2^1024 < Nat.card S → ¬ ProjectiveLinear.{0,0} S →
      ¬ ProjectiveSymplectic.{0,0} S →
      (ProjectiveUnitary.{0,0} S ∨ ProjectiveOrthogonal.{0,0} S ∨
        SuzukiFamily.{0,0} S ∨ SmallRee.{0,0} S ∨ LargeRee.{0,0} S ∨
        SplitExceptional.{0,0} S ∨ DiagramExceptional.{0,0} S) → Low S) :
    Estimates := by
  apply Estimates.of_non_projective main
  intro S _ _ _ _ ha hs hp hm
  by_cases hw : ProjectiveSymplectic.{0,0} S
  · exact Low.of_symplectic hw
  exact h S ha hs hp hw (hm.resolve_left hw)

end GI.Height.OuterBudget
