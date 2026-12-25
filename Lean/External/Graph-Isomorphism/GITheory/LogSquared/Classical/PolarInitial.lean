module

public import GITheory.LogSquared.Classical.PolarCenter
public import GITheory.LogSquared.Classical.PolarKernel
public import GITheory.LogSquared.Classical.PolarDrop

@[expose] public section

/-!
# The initial dimension drop for an absolutely irreducible projective action
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal
universe u
variable {F W : Type u} [Field F] [AddCommGroup W] [Module F W]
    {Q : QuadraticForm F W}
open GI.FiniteAlgebra Natural Module Twist.Data
variable {J K M T : Type*} [Group J] [Field K] [AddCommGroup M] [Module K M]
    [Group T] (ρ : ProjectiveRight K J M) (μ : T →* J)

variable [FiniteDimensional K M] [IsSimpleGroup T]

theorem initial_motion (hi : InnerIrreducible ρ μ) (hd : 2 ≤ finrank K M)
    {U : Type*} [AddCommGroup U] (τ : Multiplicative U →* (M ≃ₗ[K] M))
    {v : U} {t : T} (ht : t ≠ 1) (ha : Align ρ μ t (τ (ofAdd v))) :
    ∃ x, act τ v x ≠ x := by
  by_contra! hn
  have he : τ (ofAdd v) = 1 := LinearEquiv.ext hn
  rw [he] at ha
  have hs : t ∈ scalars ρ μ := ha
  rw [scalar_trivial ρ μ hi hd] at hs
  exact ht hs

variable {V : Type u} [AddCommGroup V] [Module F V] {R : QuadraticForm F V}

theorem frame_bound [Finite V] (A : Frame Q R) (hr : R.polarBilin.Nondegenerate)
    (hw : finrank F W = 6 + finrank F V) [Finite F] [Finite W] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] (hp : (p : K) ≠ 0)
    (hq : Q.polarBilin.Nondegenerate) (hm : 13 ≤ finrank F W)
    (π : omegaGroup Q →* T) (hk : π.ker ≤ Subgroup.center (omegaGroup Q))
    (hi : InnerIrreducible ρ μ) (hd : 2 ≤ finrank K M) :
    Nat.card F ^ (finrank F W - 8) ≤ finrank K M := by
  have d : 7 ≤ finrank F W := by omega
  let B := A.heads hq d
  obtain ⟨τ,ha,he⟩ := B.exact_lift ρ (μ.comp π) hr (by omega)
  let _ := Module.compHom V (algebraMap (ZMod p) F)
  let _ : IsScalarTower (ZMod p) F V := IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  let _ := Module.Finite.of_finite (R := F) (M := V)
  have : Nontrivial V := finrank_pos_iff.mp (show 0 < finrank F V by omega)
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  have hn := A.quotient_ne hq d hr π hk hv
  obtain ⟨x,hx⟩ := initial_motion ρ μ hi hd τ (v := v) hn (ha v)
  have eqv (h : omegaGroup R) : ∃ a : M ≃ₗ[K] M,
      ∀ u, MulAut.conj a (τ (ofAdd u)) = τ (ofAdd (h.val u)) := by
    let a := ρ.act ((μ.comp π) (B.H h))⁻¹
    exact ⟨a,he h a ⟨1,fun _ => by simp [a]⟩⟩
  obtain ⟨f,_,hf,hb⟩ := polar_drop (Q := R) hr (by omega) τ hp hx eqv
  have hpos : 0 < finrank K (cell τ f) := finrank_pos_iff.mpr (Submodule.nontrivial_iff_ne_bot.mpr hf)
  rw [show finrank F W - 8 = finrank F V - 2 by omega]
  exact (Nat.le_mul_of_pos_right _ hpos).trans hb

theorem initial_bound [Finite F] [Finite W] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] (hp : (p : K) ≠ 0)
    (hq : Q.polarBilin.Nondegenerate) (hm : 13 ≤ finrank F W)
    (π : omegaGroup Q →* T) (hk : π.ker ≤ Subgroup.center (omegaGroup Q))
    (hi : InnerIrreducible ρ μ) (hd : 2 ≤ finrank K M) :
    Nat.card F ^ (finrank F W - 8) ≤ finrank K M := by
  obtain ⟨P,S,D,hr,hw⟩ := three_planes hq hm
  exact frame_bound ρ μ (triple P S D) hr hw hp hq hm π hk hi hd

end GI.LogSquared.Classical.Polar
