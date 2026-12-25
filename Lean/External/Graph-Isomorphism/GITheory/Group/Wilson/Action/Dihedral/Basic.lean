module

public import GITheory.Group.Wilson.Action.Roots

@[expose] public section

/-!
# The two simple reflections on sixteen roots

The reflections act on the indices by subtraction from eight and
six, respectively. Their product moves each index two steps ahead.
The corresponding elements of the concrete group are involutions.
-/

namespace GI.Wilson

def rhoPerm : Equiv.Perm (Fin 16) where
  toFun i := 8 - i
  invFun i := 8 - i
  left_inv := by change ∀ i : Fin 16, 8 - (8 - i) = i; decide
  right_inv := by change ∀ i : Fin 16, 8 - (8 - i) = i; decide

def sigmaPerm : Equiv.Perm (Fin 16) where
  toFun i := 6 - i
  invFun i := 6 - i
  left_inv := by change ∀ i : Fin 16, 6 - (6 - i) = i; decide
  right_inv := by change ∀ i : Fin 16, 6 - (6 - i) = i; decide

def turnPerm : Equiv.Perm (Fin 16) := rhoPerm * sigmaPerm

theorem rhoPerm_apply (i : Fin 16) : rhoPerm i = 8 - i := rfl

theorem sigmaPerm_apply (i : Fin 16) : sigmaPerm i = 6 - i := rfl

theorem turnPerm_apply : ∀ i : Fin 16, turnPerm i = i + 2 := by decide

theorem rhoPerm_neg : ∀ i : Fin 16, rhoPerm (i + 8) = rhoPerm i + 8 := by decide

theorem sigmaPerm_neg : ∀ i : Fin 16, sigmaPerm (i + 8) = sigmaPerm i + 8 := by decide

theorem rhoPerm_pos : ∀ j : Fin 16, j.val < 8 → j ≠ 0 → (rhoPerm j).val < 8 := by
  decide

theorem sigmaPerm_pos : ∀ j : Fin 16, j.val < 8 → j ≠ 7 → (sigmaPerm j).val < 8 := by
  decide

variable {F : Type*} [Field F] [CharP F 2] (τ : F ≃+* F)

def reflectR : group τ := ⟨rho F, rho_mem τ⟩

def reflectS : group τ := ⟨sigma F, sigma_mem τ⟩

def rotate : group τ := reflectR τ * reflectS τ

theorem reflectR_inv : (reflectR τ)⁻¹ = reflectR τ := by
  exact Subtype.ext (LinearEquiv.ext fun _ => rfl)

theorem reflectS_inv : (reflectS τ)⁻¹ = reflectS τ := by
  exact Subtype.ext (LinearEquiv.ext fun _ => rfl)

theorem reflectR_sq : reflectR τ * reflectR τ = 1 := by
  simpa only [reflectR_inv] using inv_mul_cancel (reflectR τ)

theorem reflectS_sq : reflectS τ * reflectS τ = 1 := by
  simpa only [reflectS_inv] using inv_mul_cancel (reflectS τ)

theorem rotate_eight : rotate τ ^ 8 = 1 :=
  Subtype.ext (turn_eight F)

end GI.Wilson
