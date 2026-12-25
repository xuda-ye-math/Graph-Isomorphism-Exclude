module

public import GITheory.Group.Height.Outer.Geck.Weights.Simple
public import GITheory.Group.Geck.Opposite

@[expose] public section

/-!
# Cubic exponentials of the simple operators

The integral divided powers give fourth-power vanishing in every
characteristic. In characteristic zero they recover the usual cubic
exponential. The Geck involution identifies all powers of the opposite
operator with the corresponding positive powers.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing Matrix
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K] [Fintype ι] (i : b.support)

theorem F_pow_mulVec (n : ℕ) (x : Index b → K) :
    (F K i)^n *ᵥ x = flip b K ((E K i)^n *ᵥ flip b K x) := by
  induction n with
  | zero => rw [pow_zero,pow_zero,one_mulVec,one_mulVec,flip_twice]
  | succ n ih =>
    rw [pow_succ',pow_succ',← mulVec_mulVec,← mulVec_mulVec,ih]
    exact (flip_raise i _).symm

variable [P.IsReduced]

theorem E_square_mulVec (x : Index b → K) :
    (E K i)^2 *ᵥ x = (2:K) • second i x := by
  rw [pow_two,← mulVec_mulVec]
  exact raise_raise i x

theorem E_cube_mulVec (x : Index b → K) :
    (E K i)^3 *ᵥ x = (6:K) • third i x := by
  rw [pow_succ',pow_two,← mulVec_mulVec,← mulVec_mulVec]
  exact raise_cube i x

variable (K) in
theorem E_pow_four (j : b.support) : (E K j)^4 = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [pow_succ',← mulVec_mulVec,E_cube_mulVec,mulVec_smul,zero_mulVec]
  change (6:K) • raise j (third j x) = 0
  rw [raise_third,smul_zero]

variable (K) in
theorem F_pow_four (j : b.support) : (F K j)^4 = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  rw [F_pow_mulVec,E_pow_four,zero_mulVec,zero_mulVec,map_zero]

variable [CharZero K]

theorem positive_exp (a : K) :
    matrix (positive i a) =
      1 + a • E K i + (a^2/2) • ((E K i)^2) + (a^3/6) • ((E K i)^3) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  simp only [matrix_mulVec,expansion,add_mulVec,smul_mulVec,one_mulVec,
    E_square_mulVec,E_cube_mulVec,smul_smul,div_mul_cancel₀ _ (by norm_num : (2:K) ≠ 0),
    div_mul_cancel₀ _ (by norm_num : (6:K) ≠ 0)]
  rfl

theorem negative_exp (a : K) :
    matrix (negative i a) =
      1 + a • F K i + (a^2/2) • ((F K i)^2) + (a^3/6) • ((F K i)^3) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro x
  simp only [matrix_mulVec,negative_expansion,add_mulVec,smul_mulVec,one_mulVec,
    F_pow_mulVec,E_square_mulVec,E_cube_mulVec,map_smul,smul_smul,
    div_mul_cancel₀ _ (by norm_num : (2:K) ≠ 0),div_mul_cancel₀ _ (by norm_num : (6:K) ≠ 0)]
  rfl

end GI.Geck.Bruhat
