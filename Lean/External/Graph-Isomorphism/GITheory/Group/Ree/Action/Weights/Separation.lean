module

public import GITheory.Group.Ree.Action.Basic

@[expose] public section

/-!
# Separation of the seven torus weights

Write a quotient of two weights as `t ^ a * (π t) ^ b`. If this equals
one, applying the twist and cubing gives a second equation. Eliminating
the twisted factor shows that the order of `t` divides `3*a^2 - b^2`.
For distinct weights the absolute value is between one and eight.
-/

namespace GI.Ree

variable {F : Type*} [Field F] {π : F ≃+* F}

private def twistedUnit (π : F ≃+* F) : Fˣ →* Fˣ :=
  Units.map π.toRingHom.toMonoidHom

private theorem twist_order (hπ : Twist π) (t : Fˣ) (a b : ℤ)
    (h : t ^ a * twistedUnit π t ^ b = 1) :
    (orderOf t : ℤ) ∣ 3*a^2 - b^2 := by
  have h3 : twistedUnit π (twistedUnit π t) ^ (3 : ℤ) = t := by
    apply Units.ext
    rw [Units.val_zpow_eq_zpow_val,zpow_ofNat]
    exact hπ t.val
  have hs : t ^ b * twistedUnit π t ^ (a*3) = 1 := by
    have hh := congrArg (fun z => twistedUnit π z ^ (3 : ℤ)) h
    rw [map_mul,map_zpow,map_zpow,map_one,mul_zpow,← zpow_mul,← zpow_mul,
      zpow_mul' (twistedUnit π (twistedUnit π t)) b 3,h3,one_zpow,mul_comm] at hh
    exact hh
  apply orderOf_dvd_iff_zpow_eq_one.mpr
  rw [show 3*a^2 - b^2 = a*(a*3) - b*b by ring,zpow_sub,mul_inv_eq_one]
  apply mul_right_cancel (b := twistedUnit π t ^ (b*(a*3)))
  calc
    _ = (t ^ a * twistedUnit π t ^ b) ^ (a*3) := by
      rw [mul_zpow,← zpow_mul,← zpow_mul]
    _ = (t ^ b * twistedUnit π t ^ (a*3)) ^ b := by rw [h,hs,one_zpow,one_zpow]
    _ = _ := by rw [mul_zpow,← zpow_mul,← zpow_mul,mul_comm (a*3) b]

private def firstExponent : Fin 7 → ℤ := ![0,1,-1,0,1,-1,0]
private def secondExponent : Fin 7 → ℤ := ![1,-1,2,0,-2,1,-1]

private theorem weight_formula (π : F ≃+* F) (t : Fˣ) (i : Fin 7) :
    weights π t i =
      (t ^ firstExponent i * twistedUnit π t ^ secondExponent i : Fˣ).val := by
  fin_cases i <;>
    norm_num [weights,firstExponent,secondExponent,twistedUnit,div_eq_mul_inv,mul_comm]

private theorem weight_bound : ∀ i j : Fin 7, i ≠ j →
    (3 * (firstExponent i - firstExponent j)^2 -
      (secondExponent i - secondExponent j)^2).natAbs ∈ Set.Icc 1 8 := by
  decide

theorem weights_injective_of_order (hπ : Twist π) {t : Fˣ} (ht : 8 < orderOf t) :
    Function.Injective (weights π t) := by
  intro i j he
  by_contra hij
  rw [weight_formula,weight_formula] at he
  have hc := Units.ext he
  have hq : t ^ (firstExponent i - firstExponent j) *
      twistedUnit π t ^ (secondExponent i - secondExponent j) = 1 := by
    rw [zpow_sub,zpow_sub,mul_mul_mul_comm,← mul_inv, hc,mul_inv_cancel]
  have hd := Int.natCast_dvd.mp (twist_order hπ t _ _ hq)
  have ⟨hp,hb⟩ := weight_bound i j hij
  exact (not_le.mpr ht) ((Nat.le_of_dvd hp hd).trans hb)

theorem exists_injective_weights [Finite F] (hπ : Twist π) (hq : 27 ≤ Nat.card F) :
    ∃ t : Fˣ, Function.Injective (weights π t) := by
  obtain ⟨t,ht⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := Fˣ)
  refine ⟨t,weights_injective_of_order hπ ?_⟩
  rw [ht,Nat.card_units]
  omega

end GI.Ree
