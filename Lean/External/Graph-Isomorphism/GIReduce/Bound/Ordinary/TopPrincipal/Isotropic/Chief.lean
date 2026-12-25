module

public import GIReduce.Bound.Ordinary.TopPrincipal.Isotropic.Intertwine
public import GITheory.Algebra.Finite.Projective

@[expose] public section

/-!
# Projective lifts of an abelian chief factor

A faithful projective family has faithful conjugation on the full
endomorphism algebra. When the lifts span that algebra, the scalar
commutators separate all lifts. Their common exponent also forces
scalar powers of the representatives.
-/

noncomputable section

namespace GI.Vector.Coordinates.Isotropic

open Module GI.FiniteAlgebra

variable {E V M : Type} [Field E] [AddCommGroup V] [Module E V] [Group M]

structure Chief (τ : ProjectiveRight E M V) (r : ℕ) : Prop where
  abelian : ∀ x y : M, x*y = y*x
  exponent : ∀ x : M, x^r = 1
  faithful : ∀ x, (∃ c : Eˣ, ∀ v, τ.act x v = (c : E) • v) → x = 1
  full : Submodule.span E (Set.range fun x => (τ.act x).toLinearMap) = ⊤

abbrev lift (τ : ProjectiveRight E M V) (x : M) : End E V := (τ.act x).toLinearMap

namespace Chief

variable {τ : ProjectiveRight E M V} {r : ℕ} (H : Chief τ r)

include H in
theorem nontrivial [Nontrivial M] : Nontrivial V := by
  by_contra! h
  obtain ⟨x,hx⟩ := exists_ne (1 : M)
  exact hx (H.faithful x ⟨1, fun _ => Subsingleton.elim _ _⟩)

variable [Nontrivial V]

theorem lift_ne (τ : ProjectiveRight E M V) (x : M) : lift τ x ≠ 0 := by
  obtain ⟨v,hv⟩ := exists_ne (0 : V)
  intro e
  have h : τ.act x v = 0 := DFunLike.congr_fun e v
  exact hv ((τ.act x).injective (h.trans (map_zero _).symm))

theorem scalar (τ : ProjectiveRight E M V) {x : M}
    (h : ∀ A, τ.conjugation.act x A = A) :
    ∃ c : Eˣ, ∀ v, τ.act x v = (c : E) • v := by
  have hm : lift τ x ∈ Set.center (End E V) := by
    rw [Semigroup.mem_center_iff]
    intro A
    apply LinearMap.ext
    intro v
    have e := DFunLike.congr_fun (h A) (τ.act x v)
    rw [τ.conjugation_apply, LinearEquiv.symm_apply_apply] at e
    exact e.symm
  obtain ⟨c,hc,e⟩ := End.mem_center_iff.mp hm
  have he (v : V) : τ.act x v = c • v := DFunLike.congr_fun e v
  have hn : c ≠ 0 := by
    intro h
    apply lift_ne τ x
    apply LinearMap.ext
    intro v
    rw [lift, LinearEquiv.coe_toLinearMap, he, h, zero_smul, LinearMap.zero_apply]
  exact ⟨Units.mk0 c hn, he⟩

include H in
theorem injective : Function.Injective τ.conjugation.act := by
  intro x y he
  apply mul_inv_eq_one.mp
  apply H.faithful
  apply scalar
  intro A
  rw [τ.conjugation.act_mul, he, ← τ.conjugation.act_mul, mul_inv_cancel,
    τ.conjugation.act_one]

omit [Nontrivial V] in
theorem multiply (τ : ProjectiveRight E M V) (x y : M) :
    ∃ c : Eˣ, lift τ x * lift τ y = (c : E) • lift τ (y*x) := by
  obtain ⟨c,hc⟩ := τ.act_mul y x
  refine ⟨c⁻¹, LinearMap.ext fun v => ?_⟩
  rw [mul_apply_eq_comp, LinearMap.smul_apply]
  change τ.act x (τ.act y v) = _ • τ.act (y*x) v
  rw [hc, ← mul_smul, Units.inv_mul, one_smul]

include H in
theorem scalar_pow (x : M) : ∃ c : Eˣ, lift τ x ^ r = (c : E) • (1 : End E V) := by
  obtain ⟨e, he⟩ := scalar τ τ.conjugation.act_one
  have h₁ : lift τ 1 = (e : E) • (1 : End E V) := LinearMap.ext he
  have hp (k : ℕ) : ∃ c : Eˣ, lift τ x ^ k = (c : E) • lift τ (x ^ k) := by
    induction k with
    | zero =>
      exact ⟨e⁻¹, by rw [pow_zero, pow_zero, h₁, ← mul_smul, Units.inv_mul, one_smul]⟩
    | succ k ih =>
      obtain ⟨a,ha⟩ := ih
      obtain ⟨b,hb⟩ := multiply τ x (x^k)
      exact ⟨a*b, by rw [pow_succ', ha, mul_smul_comm, hb, ← mul_smul, pow_succ,
        Units.val_mul]⟩
  obtain ⟨c,hc⟩ := hp r
  exact ⟨c*e, by rw [hc, H.exponent, h₁, ← mul_smul, Units.val_mul]⟩

omit [Nontrivial V] in
include H in
theorem rel (x y : M) : ∃ c : E, Rel (lift τ x) (lift τ y) (lift τ x) c := by
  obtain ⟨a,ha⟩ := multiply τ x y
  obtain ⟨b,hb⟩ := multiply τ y x
  exact ⟨(a : E) * (↑b⁻¹ : E), by
    rw [Rel, ha, hb, H.abelian x y, mul_smul, ← mul_smul (↑b⁻¹ : E), Units.inv_mul, one_smul]⟩

end Chief
end GI.Vector.Coordinates.Isotropic
