module

public import GITheory.Group.Height.Outer.PSp.Field.Swap
public import GITheory.Group.Height.Outer.PSp.Geometry.Semilinear
public import GITheory.Group.Height.Outer.PSp.Lines.Action
public import GITheory.Group.Height.Outer.PSp.Lines.Directions
public import GITheory.Group.Height.Outer.PSp.Quotient.Index

@[expose] public section

/-!
# Commutators of transvection-preserving automorphisms are inner

Semilinearization supplies maps on all projective lines. The isometry
comparing the two orders of composition yields a conjugation with the
same line action as the commutator. Faithfulness identifies the two.
-/

namespace GI.Height.OuterBudget.Symp

open GI.Symplectic GI.Simple
open scoped commutatorElement
attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

variable {F E T : Type*} [Field F] [Field E] [Algebra F E] [Group T] {ℓ : E →ₗ[F] F}
variable [Finite F] [Finite E]
variable (hℓ : ℓ 1 = 1) (q : Sp ℓ →* T) (hq : Function.Surjective q)
    (hk : q.ker ≤ Subgroup.center (Sp ℓ)) (hn : 2 ≤ Module.finrank F E)

include hℓ hq hk hn

theorem realization (e : MulAut T) (he : ∀ (v : E × E) (c : F), ∃ (w : E × E) (d : F),
    e (q (scaled ℓ v c)) = q (scaled ℓ w d)) :
    ∃ σ : RingAut F, ∃ g : (E × E) ≃ₛₗ[(σ : F →+* F)] (E × E),
      Follows q e g ∧ (∀ x y, pair ℓ (g x) (g y) = 0 ↔ pair ℓ x y = 0) := by
  obtain ⟨f,_,_,hf,h⟩ := directions hℓ q hq hk e he
  have hd : 3 ≤ Module.finrank F (E × E) := by
    let _ := Module.Finite.of_finite (R := F) (M := E)
    rw [Module.finrank_prod]
    omega
  obtain ⟨σ,g,hg,ho⟩ := semilinearize hℓ hd f hf
  refine ⟨σ,g,Follows.replace (f := f) h ?_,ho⟩
  intro v
  obtain ⟨r,hr⟩ := Submodule.span_singleton_eq_span_singleton.mp (hg v).symm
  exact ⟨r,hr.symm⟩

variable [IsSimpleGroup T] [Group.IsPerfect T]

theorem commutator_inner (e e' : MulAut T)
    (he : ∀ (v : E × E) (c : F), ∃ (w : E × E) (d : F),
      e (q (scaled ℓ v c)) = q (scaled ℓ w d))
    (he' : ∀ (v : E × E) (c : F), ∃ (w : E × E) (d : F),
      e' (q (scaled ℓ v c)) = q (scaled ℓ w d)) :
    ⁅e,e'⁆ ∈ inner T := by
  obtain ⟨σ,g,hg,hgo⟩ := realization hℓ q hq hk hn e he
  obtain ⟨τ,h,hh,hho⟩ := realization hℓ q hq hk hn e' he'
  obtain ⟨a,r,ha⟩ := swap_isometry hℓ hgo hho
  have h₁ := hg.mul hh
  have h₂ : Follows q (MulAut.conj (q a) * (e' * e)) (fun v => g (h v)) :=
    ((Follows.inner q a).mul (hh.mul hg)).replace fun v => ⟨r,ha v⟩
  have heq := h₁.ext h₂ hℓ hq hk (g.surjective.comp h.surjective) (by simp)
  refine ⟨q a,?_⟩
  rw [commutatorElement_def,mul_assoc,← mul_inv_rev,heq,mul_inv_cancel_right]

theorem derived_of_recognition [Finite T] (U : Subgroup (MulAut T)) (hu : U.index ≤ 4)
    (h : ∀ e ∈ U, ∀ (v : E × E) (c : F), ∃ (w : E × E) (d : F),
      e (q (scaled ℓ v c)) = q (scaled ℓ w d)) :
    Subgroup.derivedSeries (Outer T) 4 = ⊥ :=
  derived_of_index U hu (fun e he e' he' => commutator_inner hℓ q hq hk hn e e' (h e he) (h e' he'))

end GI.Height.OuterBudget.Symp
