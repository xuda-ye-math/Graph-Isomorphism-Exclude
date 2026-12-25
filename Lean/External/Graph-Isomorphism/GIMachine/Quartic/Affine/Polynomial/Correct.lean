module

public import GIMachine.Quartic.Affine.Polynomial.Scan

@[expose] public section

/-!
# Long division returns the Euclidean pair

After i passes the remaining polynomial has vanishing coefficients
at every position beyond the next pivot. The final comparison uses
the polynomial degree, so a constant nonzero divisor is covered too.
-/

namespace GI.RAM.Quartic.Factor.Division

noncomputable section

open Polynomial

variable {K : Type} [Field K] (f g : K[X])

theorem update_coeff (j k : ℕ) (s : K[X] × K[X]) :
    (update g j s).2.coeff (k+j) =
      s.2.coeff (k+j) - s.2.coeff (g.natDegree+j) * g.leadingCoeff⁻¹ * g.coeff k := by
  simp only [update,term,coeff_sub]
  rw [mul_comm g, mul_assoc, coeff_C_mul,coeff_X_pow_mul]

theorem high_zero (hg : g ≠ 0) (i : ℕ) (hi : i ≤ passes f g) :
    ∀ m : ℕ, g.natDegree + (passes f g - i) ≤ m → (state f g i).2.coeff m = 0 := by
  induction i with
  | zero =>
    intro m hm
    change f.coeff m = 0
    exact coeff_eq_zero_of_natDegree_lt (by unfold passes at hm; omega)
  | succ i ih =>
    intro m hm
    let j := passes f g - (i+1)
    change g.natDegree + j ≤ m at hm
    have he : m = m-j+j := by omega
    rw [state,he,update_coeff]
    by_cases h : m-j = g.natDegree
    · rw [h,coeff_natDegree,mul_assoc,inv_mul_cancel₀ (leadingCoeff_ne_zero.mpr hg),
        mul_one,sub_self]
    have hk : g.natDegree < m-j := by omega
    have hz := ih (by omega) (m-j+j) (by unfold j at *; omega)
    rw [hz,coeff_eq_zero_of_natDegree_lt hk,mul_zero,sub_zero]

theorem remainder (hg : g ≠ 0) :
    (state f g (passes f g)).2.degree < g.degree := by
  rw [degree_eq_natDegree hg,degree_lt_iff_coeff_zero]
  simpa only [Nat.sub_self,Nat.add_zero] using high_zero f g hg (passes f g) le_rfl

theorem result : state f g (passes f g) = (f / g,f % g) := by
  by_cases hg : g = 0
  · subst g
    rw [zero_divisor,EuclideanDomain.mod_zero,EuclideanDomain.div_zero]
  let s := state f g (passes f g)
  have hid : g * s.1 + s.2 = f := identity f g _
  have hd : g ∣ f - s.2 := ⟨s.1,sub_eq_iff_eq_add.mpr hid.symm⟩
  have hr : f % g = s.2 :=
    (mod_eq_of_dvd_sub hd).trans ((mod_eq_self_iff hg).mpr (remainder f g hg))
  have hq := EuclideanDomain.div_add_mod f g
  rw [hr] at hq
  exact Prod.ext (mul_left_cancel₀ hg (add_right_cancel (hid.trans hq.symm))) hr.symm

end

end GI.RAM.Quartic.Factor.Division
