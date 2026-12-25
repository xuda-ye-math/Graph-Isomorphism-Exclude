module

public import GITheory.Group.Ree.Action.Basic

@[expose] public section

/-!
# The split torus of the small Ree group

The diagonal parametrization identifies the split torus with the unit
group of the defining field. Its top left entry recovers the parameter
after applying the inverse field automorphism.
-/

namespace GI.Ree

variable {F : Type*} [Field F] (π : F ≃+* F)

theorem weights_mul (t u : Fˣ) (i : Fin 7) :
    weights π (t * u) i = weights π t i * weights π u i := by
  fin_cases i <;> simp [weights,map_mul,mul_pow,div_eq_mul_inv] <;> ring

theorem D_mul (t u : Fˣ) : D π (t * u) = D π t * D π u := by
  unfold D
  rw [Matrix.diagonal_mul_diagonal,funext (weights_mul π t u)]

theorem D_one : D π 1 = 1 := by
  have hw : weights π 1 = fun _ => 1 := by
    funext i
    fin_cases i <;> simp [weights]
  rw [D,hw,Matrix.diagonal_one]

variable [CharP F 3]

theorem diagonal_zero (t : Fˣ) : (diagonal π t).val.val 0 0 = π t.val := by
  change D π t 0 0 = _
  rw [D,Matrix.diagonal_apply_eq]
  rfl

theorem diagonal_injective : Function.Injective (diagonal π) := by
  intro t u he
  apply Units.ext
  apply π.injective
  rw [← diagonal_zero π t,he,diagonal_zero]

theorem diagonal_one : diagonal π 1 = 1 :=
  Subtype.ext (Units.ext (D_one π))

theorem diagonal_mul (t u : Fˣ) :
    diagonal π (t * u) = diagonal π t * diagonal π u :=
  Subtype.ext (Units.ext (D_mul π t u))

noncomputable def diagonalHom : Fˣ →* group π where
  toFun := diagonal π
  map_one' := diagonal_one π
  map_mul' := diagonal_mul π

theorem diagonal_inv (t : Fˣ) : diagonal π t⁻¹ = (diagonal π t)⁻¹ :=
  map_inv (diagonalHom π) t

/-- The split torus in the seven-dimensional representation. -/
noncomputable def H : Subgroup (group π) := (diagonalHom π).range

theorem mem_H (g : group π) : g ∈ H π ↔ ∃ t, diagonal π t = g := Iff.rfl

theorem diagonal_mem_H (t : Fˣ) : diagonal π t ∈ H π := ⟨t,rfl⟩

noncomputable def diagonalEquiv : Fˣ ≃* H π :=
  MonoidHom.ofInjective (f := diagonalHom π) (diagonal_injective π)

theorem diagonalEquiv_apply (t : Fˣ) : (diagonalEquiv π t).val = diagonal π t := rfl

theorem H_cyclic [Finite F] : IsCyclic (H π) :=
  (diagonalEquiv π).isCyclic.mp inferInstance

theorem H_card [Finite F] : Nat.card (H π) = Nat.card F - 1 := by
  rw [← Nat.card_congr (diagonalEquiv π).toEquiv,Nat.card_units]

end GI.Ree
