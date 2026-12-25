module

public import GITheory.LogSquared.Classical.PolarFamily
public import GITheory.LogSquared.Classical.PolarInitial
public import GITheory.LogSquared.Classical.PolarRecursion
public import GITheory.LogSquared.Classical.ClassifiedLines

@[expose] public section

/-!
# Polynomial-size orthogonal line families over the input field
-/

namespace GI.LogSquared.Classical.Polar
open scoped commutatorElement
open QuadraticMap Multiplicative

variable {G E : Type*} [Group G] [Group E]

open GI.Orthogonal GI.FiniteAlgebra Natural Module Twist.Data Submodule
attribute [local instance] finiteAut

variable {F W : Type} [Field F] [AddCommGroup W] [Module F W] [Finite W] [Finite F]
    {Q : QuadraticForm F W} {K M : Type*} [Field K] [AddCommGroup M] [Module K M]
    [FiniteDimensional K M] {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
    {T : Type} [Group T] [Finite T] [IsSimpleGroup T] [Group.IsPerfect T]
    {J : Subgroup (MulAut T)}
    (f : omegaGroup Q →* T) (hJ : GI.Simple.inner T ≤ J) (ρ : ProjectiveRight K J M)

set_option exponentiation.threshold 400

theorem absorb {q m h : ℕ} (hq : 0 < q) (hm : 20 ≤ m) (hv : q^(m-8) ≤ h) :
    q^m ≤ h^2 ∧ h^17*q^361 ≤ h^48 := by
  constructor
  · apply le_trans _ (Nat.pow_le_pow_left hv 2)
    rw [← pow_mul]
    exact Nat.pow_le_pow_right hq (by omega)
  rw [show 48 = 17+31 by decide,pow_add]
  apply Nat.mul_le_mul_left
  apply le_trans _ (Nat.pow_le_pow_left hv 31)
  rw [← pow_mul]
  exact Nat.pow_le_pow_right hq (by omega)

omit [Finite F] in
theorem outer_index (main : GI.CFSG) (hf : Function.Surjective f) {h : ℕ}
    (hc : Nat.card W ≤ h^2) : (toInner f hJ).range.index ≤ h^(2*GI.CFSG.Scale.outerPower) := by
  let π : omegaGroup Q →* Equiv.Perm W := {
    toFun g := g.val.toEquiv
    map_one' := rfl
    map_mul' _ _ := rfl }
  have hinj : Function.Injective π := fun _ _ he =>
    Subtype.ext (LinearEquiv.ext (fun w => congrArg (fun a : Equiv.Perm W => a w) he))
  have hs : IsSection (Equiv.Perm W) T := IsSection.of_maps π hinj f hf
  rw [pow_mul]
  exact (toInner_index f hJ hf).trans (main.outer_order T _ (hs.embedsSym_perm hc))

theorem family_bound (main : GI.CFSG) (hp : (p : K) ≠ 0) (hq : Q.polarBilin.Nondegenerate)
    (hm : 20 ≤ finrank F W) (hf : Function.Surjective f)
    (hk : f.ker ≤ Subgroup.center (omegaGroup Q))
    (hi : InnerIrreducible ρ (toInner f hJ)) (hd : 2 ≤ finrank K M) :
    Nonempty (Family ρ ((finrank K M)^(48+2*GI.CFSG.Scale.outerPower))) := by
  let μ := toInner (MonoidHom.id T) hJ
  have hi' : InnerIrreducible ρ μ := fun U h => hi U fun g => h (f g)
  have hb := initial_bound ρ μ hp hq (by omega) f hk hi' hd
  obtain ⟨hw,hr⟩ := absorb Nat.card_pos hm hb
  let _ := Module.Finite.of_finite (R := F) (M := W)
  rw [← natCard_eq_pow_finrank (K := F) (V := W)] at hw
  have : Nontrivial M := finrank_pos_iff.mp (by omega : 0 < finrank K M)
  obtain ⟨x,hx,hc⟩ := short (ρ.comap (toInner f hJ)) hp hq
  apply orbit_family ρ _ hi hx
  apply (coset_cover ρ (toInner f hJ) (x := x) hc).mono
  rw [pow_add,mul_comm ((finrank K M)^48)]
  exact Nat.mul_le_mul (outer_index f hJ main hf hw) hr

end GI.LogSquared.Classical.Polar
