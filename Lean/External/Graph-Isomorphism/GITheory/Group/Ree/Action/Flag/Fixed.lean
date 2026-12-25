module

public import GITheory.Group.Ree.Action.Frame.Group
public import GITheory.Group.Ree.Action.Flag.Jordan
public import GITheory.Group.Ree.Action.Coordinates.Normal
public import GITheory.Group.Ree.Action.Coordinates.Factors

@[expose] public section

/-!
# Upper triangular elements fixing the initial rows

The short first row of the first root generator allows conjugation
without changing the initial four entries. The frame equations then
recover both rows. Iterating gives all powers needed by the cyclicity
test, which forces the whole element to be the identity.
-/

namespace GI.Ree.Flag

open Matrix

variable {F : Type*} [Field F]

structure Fixed (g : Mat F) : Prop where
  upper : g.IsUpperTriangular
  first : g 0 = (1 : Mat F) 0
  second : g 1 = (1 : Mat F) 1

theorem first_product {A B C : Mat F}
    (h : ∀ j : Fin 7, j ≤ 3 → A 0 j = B 0 j) (hc : C.IsUpperTriangular)
    (j : Fin 7) (hj : j ≤ 3) : (A * C) 0 j = (B * C) 0 j := by
  rw [Matrix.mul_apply,Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ≤ 3
  · rw [h i hi]
  rw [hc (show j < i by omega),mul_zero,mul_zero]

theorem Fixed.alpha_mul {g : Mat F} (h : Fixed g) (π : F ≃+* F)
    (j : Fin 7) (hj : j ≤ 3) : (alpha π 1 * g) 0 j = alpha π 1 0 j := by
  rw [Matrix.mul_apply,Fin.sum_univ_seven]
  rw [h.first,h.second,h.upper (show j < 4 by omega),h.upper (show j < 5 by omega),
    h.upper (show j < 6 by omega)]
  fin_cases j <;> first | contradiction | simp [alpha,Matrix.one_apply]

variable [CharP F 3] {π : F ≃+* F}

noncomputable def generator (π : F ≃+* F) : group π := shift π 1 0 0

theorem generator_val (π : F ≃+* F) : (generator π).val.val = alpha π 1 := by
  rw [generator,shift_alpha_val]
  rfl

variable [Finite F] (hπ : Twist π)

include hπ in
theorem conjugate (g : group π) (hg : Fixed g.val.val) :
    Fixed (generator π * g * (generator π)⁻¹).val.val := by
  let a := generator π
  have ha : a ∈ U hπ := shift_mem_U hπ _ _ _
  have hb := upper_U hπ ((U hπ).inv_mem ha)
  have hu : (a * g * a⁻¹).val.val.IsUpperTriangular :=
    ((upper_U hπ ha).mul hg.upper).mul hb
  have hr (j : Fin 7) (hj : j ≤ 3) : (a * g * a⁻¹).val.val 0 j = (1 : Mat F) 0 j := by
    have he : ∀ k : Fin 7, k ≤ 3 → (a * g).val.val 0 k = a.val.val 0 k := by
      change ∀ k : Fin 7, k ≤ 3 → (a.val.val * g.val.val) 0 k = a.val.val 0 k
      rw [show a.val.val = alpha π 1 from generator_val _]
      exact hg.alpha_mul π
    have hh := first_product he hb j hj
    change (a * g * a⁻¹).val.val 0 j = (a * a⁻¹).val.val 0 j at hh
    rw [mul_inv_cancel] at hh
    exact hh
  obtain ⟨h₀,h₁⟩ := (frame hπ (a*g*a⁻¹)).first (hr 0 (by decide)) (hr 1 (by decide))
    (hr 2 (by decide)) (hr 3 le_rfl) (hu (show (0 : Fin 7) < 1 by decide))
  exact ⟨hu,h₀,h₁⟩

include hπ in
theorem fixed_power (k : ℕ) (g : group π) (hg : Fixed g.val.val) :
    ((alpha π 1 - 1) ^ k * g.val.val) 0 = ((alpha π 1 - 1) ^ k) 0 := by
  induction k generalizing g with
  | zero => rw [pow_zero,one_mul]; exact hg.first
  | succ k ih =>
    let a := generator π
    let N := (alpha π 1 - 1) ^ k
    have he : (a * g * a⁻¹).val.val * a.val.val = a.val.val * g.val.val := by
      change (a * g * a⁻¹ * a).val.val = (a * g).val.val
      rw [inv_mul_cancel_right]
    have hm : (N * alpha π 1 * g.val.val) 0 = (N * alpha π 1) 0 := by
      rw [← generator_val π,mul_assoc,← he,← mul_assoc]
      exact congrArg (fun x : Row F => x ᵥ* a.val.val) (ih _ (conjugate hπ g hg))
    rw [pow_succ,mul_sub,mul_one,sub_mul]
    ext i
    rw [Matrix.sub_apply,Matrix.sub_apply,hm,ih g hg]

include hπ in
theorem fixed_eq_one (g : group π) (hg : Fixed g.val.val) : g = 1 :=
  Subtype.ext (Units.ext ((alpha_regular π).cyclic (fun k => fixed_power hπ k g hg)))

end GI.Ree.Flag
