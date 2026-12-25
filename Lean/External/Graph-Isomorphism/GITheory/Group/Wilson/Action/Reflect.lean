module

public import GITheory.Group.Wilson.Action.Opposite

@[expose] public section

/-!
# The two reflections on all sixteen root groups

Both reflections invert the turn. Their action on the simple roots
therefore determines their action on every rotated root, with no
change of root parameters.
-/

namespace GI.Wilson

variable {F : Type*} [Field F] [CharP F 2] {τ : F ≃+* F}

private theorem spin_reflect (g x : Ambient F)
    (hg : g * turn F * g⁻¹ = (turn F)⁻¹) (j k q : ℕ)
    (hx : g*x*g⁻¹ = spin F q x) (h : j+k = q ∨ j+k = q+8) :
    g * spin F j x * g⁻¹ = spin F k x := by
  have he : (turn F ^ j)⁻¹ * turn F ^ q = turn F ^ k := by
    rw [inv_mul_eq_iff_eq_mul,← pow_add]
    rcases h with h|h
    · rw [h]
    rw [h,pow_add,turn_eight,mul_one]
  have hh : MulAut.conj g (turn F) = (turn F)⁻¹ := hg
  have hy : MulAut.conj g x = spin F q x := hx
  change MulAut.conj g (turn F ^ j * x * (turn F ^ j)⁻¹) = _
  rw [map_mul,map_mul,map_inv,map_pow,hh,inv_pow,hy,spin,spin]
  conv_rhs => rw [← he]
  simp only [mul_inv_rev,mul_assoc]

private theorem rho_turn : rho F * turn F * (rho F)⁻¹ = (turn F)⁻¹ := by
  rw [turn,← mul_assoc,show rho F * rho F = 1 from
    LinearEquiv.ext (fun x => funext (fun i => congrArg x (first_twice i)))]
  rw [one_mul,mul_inv_rev]
  rfl

private theorem sigma_turn : sigma F * turn F * (sigma F)⁻¹ = (turn F)⁻¹ := by
  rw [turn,mul_assoc, mul_inv_cancel_right,mul_inv_rev]
  rfl

private theorem rho_long (τ : F ≃+* F) (a : F) :
    rho F * long τ a * (rho F)⁻¹ = spin F 5 (long τ a) := by
  have he : turn F * sigma F = rho F := by
    rw [turn,mul_assoc,show sigma F * sigma F = 1 from LinearEquiv.ext swap_twice,mul_one]
  have hx := sigma_long τ a
  rw [← he,mul_inv_rev,spin,show 5 = 1+4 by decide,pow_add,pow_one,mul_inv_rev]
  rw [spin] at hx
  simp only [mul_assoc]
  simpa only [mul_assoc] using congrArg (fun x => turn F * x * (turn F)⁻¹) hx

private theorem sigma_swift (hτ : Twist τ) (a b : F) :
    sigma F * swift hτ a b * (sigma F)⁻¹ = spin F 3 (swift hτ a b) := by
  have he : (turn F)⁻¹ * rho F = sigma F := by
    rw [turn,mul_inv_rev,inv_mul_cancel_right]
    rfl
  have hx := rho_swift hτ a b
  have hr := congrArg (fun x => (turn F)⁻¹ * x * turn F) hx
  rw [spin,pow_succ' (turn F) 3,mul_inv_rev] at hr
  simp only [mul_assoc,inv_mul_cancel_left,inv_mul_cancel,mul_one] at hr
  rw [← he,mul_inv_rev,inv_inv,spin]
  simpa only [mul_assoc] using hr

theorem rho_rootElt (hτ : Twist τ) (i : Fin 16) (a b : F) :
    rho F * rootElt hτ i a b * (rho F)⁻¹ = rootElt hτ (8-i) a b := by
  have hp : (8-i).val % 2 = 0 ↔ i.val % 2 = 0 := by fin_cases i <;> decide
  rw [rootElt,rootElt,if_congr hp rfl rfl]
  split
  · apply spin_reflect _ _ rho_turn _ _ _ (rho_swift hτ a b)
    fin_cases i <;> first | contradiction | decide
  apply spin_reflect _ _ rho_turn _ _ _ (rho_long τ a)
  fin_cases i <;> first | contradiction | decide

theorem sigma_rootElt (hτ : Twist τ) (i : Fin 16) (a b : F) :
    sigma F * rootElt hτ i a b * (sigma F)⁻¹ = rootElt hτ (6-i) a b := by
  have hp : (6-i).val % 2 = 0 ↔ i.val % 2 = 0 := by fin_cases i <;> decide
  rw [rootElt,rootElt,if_congr hp rfl rfl]
  split
  · apply spin_reflect _ _ sigma_turn _ _ _ (sigma_swift hτ a b)
    fin_cases i <;> first | contradiction | decide
  apply spin_reflect _ _ sigma_turn _ _ _ (sigma_long τ a)
  fin_cases i <;> first | contradiction | decide

end GI.Wilson
