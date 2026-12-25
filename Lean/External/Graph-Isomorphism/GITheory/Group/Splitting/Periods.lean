module

public import GITheory.Group.Splitting.Minimum

@[expose] public section

/-!
# A polynomial bound on the order of each element

For a prime dividing the order, the order divided by that prime still
moves a linear number of points. Each such point has a full local
valuation at that prime. Multiply the periods of all points to treat
all primes at once.
-/

namespace GI.Splitting

open Equiv Primitive Function

variable {X : Type*} [Fintype X]

omit [Fintype X] in
theorem period_order (a : Perm X) (x : X) : IsPeriodicPt a (orderOf a) x := by
  change (⇑a)^[orderOf a] x = x
  rw [a.iterate_eq_pow,pow_orderOf_eq_one]
  rfl

theorem period_pos (a : Perm X) (x : X) : 0 < minimalPeriod a x :=
  (period_order a x).minimalPeriod_pos (orderOf_pos _)

theorem full_valuation (a : Perm X) (x : X) {p : ℕ} (hp : p.Prime)
    (h : p ∣ orderOf a) (hx : (a^(orderOf a / p)) x ≠ x) :
    (orderOf a).factorization p ≤ (minimalPeriod a x).factorization p := by
  have ha := orderOf_pos a
  have hd := Nat.div_pos (Nat.le_of_dvd ha h) hp.pos
  have he := period_pos a x
  have hb := (Nat.factorization_le_iff_dvd he.ne' ha.ne').mpr
    (period_order a x).minimalPeriod_dvd
  by_contra! hlt
  apply hx
  rw [← a.iterate_eq_pow]
  apply (isPeriodicPt_minimalPeriod a x).trans_dvd
  apply (Nat.factorization_le_iff_dvd he.ne' hd.ne').mp
  intro q
  rw [Nat.factorization_div h, hp.factorization, Finsupp.tsub_apply]
  by_cases hq : p = q
  · subst q
    rw [Finsupp.single_eq_same]
    omega
  · rw [Finsupp.single_eq_of_ne (Ne.symm hq), Nat.sub_zero]
    exact hb q

variable [DecidableEq X] {H : Subgroup (Perm X)}

theorem order_dvd_periods (hd : Double H) (hna : ¬ alternatingGroup X ≤ H)
    {a : Perm X} (ha : a ∈ H) :
    orderOf a ^ Fintype.card X ∣ (∏ x, minimalPeriod a x) ^ 16 := by
  have he : ∀ x ∈ (Finset.univ : Finset X), minimalPeriod a x ≠ 0 :=
    fun x _ => (period_pos a x).ne'
  have hp := orderOf_pos a
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne')
    (pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr he))).mp
  intro p
  rw [Nat.factorization_pow, Nat.factorization_pow, Nat.factorization_prod he,
      Finsupp.smul_apply, Finsupp.smul_apply, Finset.sum_apply', smul_eq_mul, smul_eq_mul]
  by_cases h : p.Prime
  · by_cases h' : p ∣ orderOf a
    · let b := a^(orderOf a / p)
      have hb : b ≠ 1 := fun h1 =>
        (Nat.div_lt_self hp h.one_lt).not_ge (Nat.le_of_dvd
          (Nat.div_pos (Nat.le_of_dvd hp h') h.pos) (orderOf_dvd_iff_pow_eq_one.mpr h1))
      have hl := minimum_degree hd hna (H.pow_mem ha _) hb
      refine (Nat.mul_le_mul_right _ hl).trans ?_
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      calc
        _ = ∑ _ ∈ b.support, (orderOf a).factorization p := by simp [b]
        _ ≤ ∑ x ∈ b.support, (minimalPeriod a x).factorization p :=
          Finset.sum_le_sum fun x hx => full_valuation a x h h' (Perm.mem_support.mp hx)
        _ ≤ _ := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    · simp [Nat.factorization_eq_zero_of_not_dvd h']
  · simp [Nat.factorization_eq_zero_of_not_prime _ h]

theorem element_order [Nonempty X] (hd : Double H) (hna : ¬ alternatingGroup X ≤ H)
    {a : Perm X} (ha : a ∈ H) : orderOf a ≤ Fintype.card X ^ 16 := by
  have he : 0 < ∏ x, minimalPeriod a x := Finset.prod_pos fun x _ => period_pos a x
  apply (Nat.pow_le_pow_iff_left (Fintype.card_pos (α := X)).ne').mp
  refine (Nat.le_of_dvd (pow_pos he _) (order_dvd_periods hd hna ha)).trans ?_
  rw [← pow_mul, mul_comm 16, pow_mul]
  apply Nat.pow_le_pow_left
  calc
    _ ≤ ∏ _ : X, Fintype.card X := Finset.prod_le_prod (fun _ _ => minimalPeriod_le_card)
    _ = _ := by simp

end GI.Splitting
