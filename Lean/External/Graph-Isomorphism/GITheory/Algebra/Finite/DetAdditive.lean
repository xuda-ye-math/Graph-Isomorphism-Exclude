module

public import GITheory.Algebra.Finite.DetPolynomial

@[expose] public section

/-!
# The first surviving coefficient is additive

Let `I` be a left ideal whose determinant coefficients of degrees
`1, …, j−1` vanish. Any two words with constant coefficient one, higher
coefficients in `I`, and the same linear coefficient have equal determinants
through degree `j`. Correct their coefficients one at a time by multiplying
on the right by `1 + z X^k`. Every correction with `k ≥ 2` leaves the
determinant unchanged through degree `j`. This argument takes place over
the given finite field and uses no polynomial-identity inference from
pointwise equalities over an infinite field.
-/

noncomputable section

namespace GI.FiniteAlgebra.Radical

open Polynomial

variable {A K ι : Type*} [Ring A] [CommRing K] [Fintype ι] [DecidableEq ι]

structure Word (I : Ideal A) (P : A[X]) : Prop where
  constant : P.coeff 0 = 1
  higher : ∀ i, 0 < i → P.coeff i ∈ I

theorem coeff_mul_atom (P : A[X]) (k : ℕ) (z : A) (i : ℕ) :
    (P * atom k z).coeff i = P.coeff i + if k ≤ i then P.coeff (i-k) * z else 0 := by
  rw [atom, mul_add, mul_one, ← mul_assoc, coeff_add, coeff_mul_X_pow', coeff_mul_C]

variable {I : Ideal A} {P Q : A[X]}

theorem Word.mul_atom (h : Word I P) {k : ℕ} (hk : 0 < k) {z : A} (hz : z ∈ I) :
    Word I (P * atom k z) := by
  constructor
  · rw [coeff_mul_atom, ite_eq_right hk.not_ge, add_zero, h.constant]
  · intro i hi
    rw [coeff_mul_atom]
    apply I.add_mem (h.higher _ hi)
    split
    · exact I.mul_mem_left _ hz
    · exact I.zero_mem

theorem word_linear {x : A} (hx : x ∈ I) : Word I (atom 1 x) := by
  have h : Word I 1 := by
    refine ⟨AddMonoidAlgebra.coeff_one_zero, fun i hi => ?_⟩
    rw [coeff_one, ite_eq_right hi.ne']
    exact I.zero_mem
  simpa only [one_mul] using h.mul_atom (k := 1) Nat.one_pos hx

theorem linear_coeff (x : A) : (atom 1 x).coeff 1 = x := by
  rw [atom, coeff_add, coeff_one, coeff_mul_X_pow', Nat.sub_self, coeff_C_zero]
  simp

theorem linear_product {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    Agree 2 (atom 1 x * atom 1 y) (atom 1 (x+y)) := by
  intro i hi
  have h := (word_linear hx).mul_atom (k := 1) Nat.one_pos hy
  have h' := word_linear (I.add_mem hx hy)
  have he : i = 0 ∨ i = 1 := by omega
  rcases he with rfl | rfl
  · exact h.constant.trans h'.constant.symm
  · rw [coeff_mul_atom, linear_coeff, linear_coeff, ite_eq_left le_rfl, Nat.sub_self,
      (word_linear hx).constant, one_mul]

theorem correct_coefficient (h : Word I P) {k : ℕ} (ha : Agree k Q P) :
    Agree (k+1) Q (P * atom k (Q.coeff k - P.coeff k)) := by
  intro i hi
  rw [coeff_mul_atom]
  by_cases he : i = k
  · subst i
    rw [ite_eq_left le_rfl, Nat.sub_self, h.constant, one_mul, add_sub_cancel]
  · have ht : i < k := by omega
    rw [ite_eq_right ht.not_ge, add_zero, ha _ ht]

variable (ρ : A →+* Matrix ι ι K)

theorem detWord_first {j : ℕ} (hj : 0 < j) (hI : ∀ z ∈ I, Agree j (D ρ z) 1)
    (hp : Word I P) (hq : Word I Q) (ha : Agree 2 Q P) :
    Agree (j+1) (detWord ρ Q) (detWord ρ P) := by
  have aux (k : ℕ) (hk : 2 ≤ k) :
      ∃ R, Word I R ∧ Agree k Q R ∧ Agree (j+1) (detWord ρ R) (detWord ρ P) := by
    induction k, hk using Nat.le_induction with
    | base => exact ⟨P, hp, ha, Agree.refl _ _⟩
    | succ k hk ih =>
      obtain ⟨R, hr, ha', hd⟩ := ih
      let z := Q.coeff k - R.coeff k
      have hz : z ∈ I := I.sub_mem (hq.higher _ (by omega)) (hr.higher _ (by omega))
      refine ⟨R * atom k z, hr.mul_atom (by omega) hz, correct_coefficient hr ha', ?_⟩
      rw [detWord_mul]
      have h := hd.mul (higher_atom ρ hj hk (hI z hz))
      rwa [mul_one] at h
  obtain ⟨R, _, ha', hd⟩ := aux (j+1) (by omega)
  exact (detWord_agree ρ ha').trans hd

theorem first_coeff_mul {j : ℕ} (hj : 0 < j) {u v : K[X]} (hu : Agree j u 1)
    (hv : Agree j v 1) : (u*v).coeff j = u.coeff j + v.coeff j := by
  have hd : X ^ (j+1) ∣ (u-1)*(v-1) := by
    have h := mul_dvd_mul (agree_iff_dvd.mp hu) (agree_iff_dvd.mp hv)
    rw [← pow_add] at h
    exact (pow_dvd_pow _ (by omega : j+1 ≤ j+j)).trans h
  have hz := X_pow_dvd_iff.mp hd j (by omega)
  rw [mul_sub, sub_mul, one_mul, mul_one, coeff_sub, coeff_sub, coeff_sub, coeff_one,
    ite_eq_right hj.ne', sub_zero, sub_eq_zero, sub_eq_iff_eq_add] at hz
  exact hz

theorem D_coeff_add {j : ℕ} (hj : 0 < j) (hI : ∀ z ∈ I, Agree j (D ρ z) 1)
    {x y : A} (hx : x ∈ I) (hy : y ∈ I) :
    (D ρ (x+y)).coeff j = (D ρ x).coeff j + (D ρ y).coeff j := by
  have h := detWord_first ρ hj hI (word_linear (I.add_mem hx hy))
    ((word_linear hx).mul_atom Nat.one_pos hy) (linear_product hx hy) j (by omega)
  rw [detWord_mul, detWord_linear, detWord_linear, detWord_linear,
    first_coeff_mul hj (hI x hx) (hI y hy)] at h
  exact h.symm

end GI.FiniteAlgebra.Radical
