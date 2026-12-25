module

public import GITheory.LogSquared.Classical.PolarTerminal

@[expose] public section

/-!
# A short line orbit by removing four planes at each moving step
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}

open Module GI.Height.OuterBudget.Quad GI.Simple.OuterOrder
variable [Finite W] [Finite F]

attribute [local instance] finiteAut
open GI.FiniteAlgebra Natural Module Twist.Data
variable {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M]

open Submodule
variable (ρ : ProjectiveRight K (omegaGroup Q) M)

variable [Nontrivial M] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    (hp : (p : K) ≠ 0) (hq : Q.polarBilin.Nondegenerate)

set_option exponentiation.threshold 400

include hp hq

theorem descend {V : Type u} [AddCommGroup V] [Module F V] [Finite V] {R : QuadraticForm F V}
    (A : Frame Q R)
    (hc : Counted A) (hr : R.polarBilin.Nondegenerate) (hm : 20 ≤ finrank F W)
    (ih : ∀ {Z : Type u} [AddCommGroup Z] [Module F Z] [Finite Z] (B : QuadraticForm F Z)
        (S : Submodule K M) (_ : Nontrivial S) (σ : ProjectiveRight K (omegaGroup B) S),
        B.polarBilin.Nondegenerate → finrank F Z < finrank F W → Short (Nat.card F) σ) :
    Short (Nat.card F) ρ := by
  have hw := hc.dim
  have hd : 7 ≤ finrank F W := by omega
  by_cases ha : ∃ v, A.Y hq hd v ∉ scalars ρ (MonoidHom.id _)
  · obtain ⟨D⟩ := plane (Levi.radical hr) (by omega)
    obtain ⟨S,hs,hb,ht⟩ := moving A ρ hq hd hr (by omega) hp D ha
    let j := A.H.comp (extend D)
    have ed := D.dimension
    obtain ⟨x,hx,hc'⟩ := ih D.tail S (Submodule.nontrivial_iff_ne_bot.mpr hs)
      (restrict ρ j S ht) (Levi.tail_nondeg D hr) (by omega)
    have hi := deeper_index A hc hr D
    rw [show finrank F V - 2 = finrank F W - 8 by omega] at hb
    refine ⟨x.val,fun he => hx (Subtype.ext he),(back ρ j ht hc').mono ?_⟩
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (paid hm hi hb)
  push Not at ha
  exact inactive ρ hq (erases_of_quiet A hq hd hr (by omega) (by omega) ha)

theorem short : Short (Nat.card F) ρ := by
  generalize he : finrank F W = m
  induction m using Nat.strong_induction_on generalizing W M with
  | ind m ih =>
    by_cases h : m ≤ 19
    · exact small_stop ρ (by omega)
    obtain ⟨P,S,T,hr,ht⟩ := three_planes hq (by omega)
    refine descend ρ hp hq _ (counted_triple P S T) hr (by omega) ?_
    intro Z _ _ _ B U hn σ hb hz
    exact ih _ (by omega : finrank F Z < m) (M := ↥U) σ hb rfl

end GI.LogSquared.Classical.Polar
