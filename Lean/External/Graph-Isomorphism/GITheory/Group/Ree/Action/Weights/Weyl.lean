module

public import GITheory.Group.Ree.Action.Weights.Torus

@[expose] public section

/-!
# The Weyl element of the small Ree group

The signed reversal acts on rows by negating and reversing their seven
entries. Opposite diagonal weights are reciprocals, so the reversal
inverts the split torus.
-/

namespace GI.Ree

open Matrix

variable {F : Type*} [Field F] (π : F ≃+* F)

theorem vecMul_reversal (x : Fin 7 → F) (i : Fin 7) :
    (x ᵥ* (reversal F).val) i = -x i.rev := by
  change (x ᵥ* -((Fin.revPerm : Equiv.Perm (Fin 7))⁻¹.permMatrix F)) i = _
  rw [vecMul_neg,vecMul_permMatrix]
  rfl

theorem reversal_mul (F : Type*) [Field F] : (reversal F).val * (reversal F).val = 1 := by
  apply Matrix.ext_iff_vecMul.mpr
  intro x
  rw [← vecMul_vecMul,vecMul_one]
  funext i
  rw [vecMul_reversal,vecMul_reversal,Fin.rev_rev,neg_neg]

theorem weights_rev (t : Fˣ) (i : Fin 7) :
    weights π t⁻¹ i.rev = weights π t i := by
  fin_cases i <;> simp [weights,Fin.rev,div_eq_mul_inv] <;> field_simp

theorem reversal_D (t : Fˣ) : (reversal F).val * D π t = D π t⁻¹ * (reversal F).val := by
  apply Matrix.ext_iff_vecMul.mpr
  intro x
  rw [← vecMul_vecMul,← vecMul_vecMul]
  funext i
  rw [D,D,vecMul_diagonal,vecMul_reversal,vecMul_reversal,vecMul_diagonal,weights_rev,neg_mul]

variable [CharP F 3]

/-- The signed coordinate reversal as an element of the Ree group. -/
noncomputable def weyl : group π :=
  ⟨reversal F,Subgroup.subset_closure (Or.inr (Or.inr (Or.inr (Or.inr rfl))))⟩

theorem weyl_mul : weyl π * weyl π = 1 := Subtype.ext (Units.ext (reversal_mul F))

theorem weyl_inv : (weyl π)⁻¹ = weyl π := inv_eq_of_mul_eq_one_right (weyl_mul π)

theorem weyl_diagonal (t : Fˣ) :
    weyl π * diagonal π t = diagonal π t⁻¹ * weyl π :=
  Subtype.ext (Units.ext (reversal_D π t))

theorem weyl_inverts (h : group π) (hh : h ∈ H π) :
    weyl π * h * (weyl π)⁻¹ = h⁻¹ := by
  obtain ⟨t,rfl⟩ := (mem_H π h).mp hh
  rw [weyl_diagonal,mul_inv_cancel_right,diagonal_inv]

end GI.Ree
