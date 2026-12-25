module

public import GITheory.Group.Ree.Action.Basic

@[expose] public section

/-!
# The two noncentral torus characters in the small Ree group

On the first coordinate of the unipotent subgroup the torus acts through
a bijective character. The twist identity gives its inverse explicitly.
The other character governs conjugation of the beta matrices.
-/

namespace GI.Ree

open Matrix

variable {F : Type*} [Field F] (π : F ≃+* F)

/-- The multiplier on the first root coordinate. -/
def scalar (t : Fˣ) : F := t.val ^ 2 / (π t.val) ^ 3

/-- The multiplier on the second root coordinate. -/
def scalarBeta (t : Fˣ) : F := (π t.val) ^ 3 / t.val

theorem scalar_ne_zero (t : Fˣ) : scalar π t ≠ 0 := by simp [scalar]

theorem scalarBeta_ne_zero (t : Fˣ) : scalarBeta π t ≠ 0 := by simp [scalarBeta]

variable {π : F ≃+* F}

theorem twist_scalar (hπ : Twist π) (t : Fˣ) :
    π (scalar π t) = (π t.val) ^ 2 / t.val := by
  rw [scalar,map_div₀,map_pow,hπ.cube]

theorem twist_scalarBeta (hπ : Twist π) (t : Fˣ) :
    π (scalarBeta π t) = t.val / π t.val := by
  rw [scalarBeta,map_div₀,hπ.cube]

theorem scalar_surjective (hπ : Twist π) (a : F) (ha : a ≠ 0) :
    ∃ t : Fˣ, scalar π t = a := by
  have hn : π a ≠ 0 := by simpa using ha
  refine ⟨Units.mk0 (a ^ 2 * (π a) ^ 3) (by positivity), ?_⟩
  change (a ^ 2 * (π a) ^ 3) ^ 2 / (π (a ^ 2 * (π a) ^ 3)) ^ 3 = a
  rw [map_mul,map_pow,hπ.cube]
  field_simp

theorem scalar_inverse (hπ : Twist π) (t : Fˣ) :
    scalar π t ^ 2 * (π (scalar π t)) ^ 3 = t.val := by
  rw [twist_scalar hπ,scalar]
  field_simp

theorem scalar_injective (hπ : Twist π) : Function.Injective (scalar π) := by
  intro t u he
  apply Units.ext
  rw [← scalar_inverse hπ t,he,scalar_inverse hπ]

theorem scale_alpha (hπ : Twist π) (t : Fˣ) (x : F) :
    D π t * alpha π x = alpha π (scalar π t * x) * D π t := by
  ext i j
  rw [D,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [alpha,weights,map_mul,twist_scalar hπ]
  all_goals try unfold scalar
  all_goals field_simp

theorem scale_beta (hπ : Twist π) (t : Fˣ) (x : F) :
    D π t * beta π x = beta π (scalarBeta π t * x) * D π t := by
  ext i j
  rw [D,diagonal_mul,mul_diagonal]
  fin_cases i <;> fin_cases j <;> simp [beta,weights,map_mul,twist_scalarBeta hπ]
  all_goals try unfold scalarBeta
  all_goals field_simp

end GI.Ree
