module

public import GITheory.Group.Linear.Clifford.Primitive

@[expose] public section

/-!
# Reciprocal power bounds on an irreducible commuting family

The exponent ratio is the dimension of one simple module over its
endomorphism division ring divided by its multiplicity. Keeping both
integers gives a sharp comparison even at a nonintegral logarithm.
-/

namespace GI.Abelian.Heavy.Dual

open GI.Linear Module

/-- Count the acting ring and its commutant on a homogeneous module. -/
theorem homogeneous {R V W : Type*} [Ring R] [AddCommGroup V] [Module R V]
    [FaithfulSMul R V] [Finite V] [Nontrivial V]
    [AddCommGroup W] [Module R W] [Finite W] [IsSimpleModule R W]
    {r : ℕ} (e : V ≃ₗ[R] (Fin r → W)) :
    ∃ s : ℕ, 0 < r ∧ 0 < s ∧ Nat.card R ^ r ≤ Nat.card V ^ s ∧
      Nat.card (End R V) ^ s = Nat.card V ^ r := by
  classical
  let E := End R W
  let : Finite E := Finite.of_injective (fun f : E => (f : W → W))
    (fun _ _ h => LinearMap.ext (congrFun h))
  let : Module.Finite E W := Module.Finite.of_finite
  let s := finrank E W
  have hv : Nat.card V = Nat.card W ^ r := by
    rw [Nat.card_congr e.toEquiv,Nat.card_fun,Nat.card_fin]
  have hr : 0 < r := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,pow_zero] at hv
    exact Finite.one_lt_card.ne hv.symm
  refine ⟨s,hr,Module.finrank_pos_iff.mpr (IsSimpleModule.nontrivial R W),?_,?_⟩
  · let b := Module.finBasis E W
    let f (a : R) (i : Fin s) := Balance.act R W a (b i)
    have hi : Function.Injective f :=
      fun _ _ he => Balance.act_injective e (b.ext (congrFun he))
    have hh := Nat.card_le_card_of_injective f hi
    rw [Nat.card_fun,Nat.card_fin] at hh
    refine (Nat.pow_le_pow_left hh r).trans ?_
    rw [hv,← pow_mul,← pow_mul,mul_comm s r]
  rw [Balance.centralizer_card e,hv,Module.natCard_eq_pow_finrank (K := E) (V := W),
    ← pow_mul,← pow_mul,← pow_mul]
  change Nat.card E ^ (r*r*s) = Nat.card E ^ (s*(r*r))
  rw [mul_comm (r*r) s]

/-- Exact estimates for a pair of distinct indices in a commuting family. -/
theorem pair {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] {F V : Type*}
    [Field F] [AddCommGroup V] [Module F V] [Finite V] [Nontrivial V]
    {t : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[F] V)}
    (hs : Family.Simple t f) (hc : Family.Commuting t f)
    {i j : ι} (hi : i ∈ t) (hj : j ∈ t) (hne : i ≠ j) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ Nat.card (f i).range ^ r ≤ Nat.card V ^ s ∧
      Nat.card (f j).range ^ s ≤ Nat.card V ^ r := by
  obtain ⟨S,hS⟩ := IsAtomic.exists_atom (Submodule (Family.algebra (f i)) V)
  have := isSimpleModule_iff_isAtom.mpr hS
  obtain ⟨r,⟨e⟩⟩ := Clifford.copies S (hs.homogeneous hc hi S)
  obtain ⟨s,hr,hp,h₁,h₂⟩ := homogeneous (R := Family.algebra (f i)) (V := V) (W := S) (r := r) e
  refine ⟨r,s,hr,hp,(Nat.pow_le_pow_left (Family.card_le_algebra (f i)) r).trans h₁,?_⟩
  exact (Nat.pow_le_pow_left (Family.card_le_end (f i) (f j) (hc j hj i hi hne.symm)) s).trans h₂.le

end GI.Abelian.Heavy.Dual
