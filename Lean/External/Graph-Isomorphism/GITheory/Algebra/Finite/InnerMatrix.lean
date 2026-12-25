module

public import GITheory.Algebra.Finite.InnerLabels
public import Mathlib.Data.Matrix.Basis

@[expose] public section

/-!
# Implementing a scalar-fixing matrix automorphism by a unit

Fix a diagonal matrix unit E_rr. Choose a nonzero entry (k,u) of its
image. Column i of the change-of-basis matrix is column u of the image
of E_ir. Row i of the inverse is row k of the image of E_ri divided by
the chosen entry. The two identities below verify these formulas directly.
-/

namespace GI.FiniteAlgebra.InnerMatrix

open Matrix

variable {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]

abbrev Block (ι K : Type*) := Matrix ι ι K

theorem column (A : Block ι K) (i r : ι) :
    A * single i r 1 = ∑ j, scalar ι (A j i) * single j r 1 := by
  ext x y
  simp only [Matrix.sum_apply, scalar_apply, ← smul_eq_diagonal_mul, Matrix.smul_apply,
    Matrix.single_apply]
  by_cases h : y = r
  · subst y
    rw [mul_single_apply_same]
    simp
  · rw [mul_single_apply_of_ne _ _ _ _ _ h]
    simp [Ne.symm h]

variable (e : Block ι K ≃+* Block ι K)

def forward (r u : ι) : Block ι K := of fun x i => e (single i r 1) x u

def backward (r k u : ι) : Block ι K :=
  of fun i x => (e (single r r 1) k u)⁻¹ * e (single r i 1) k x

theorem intertwines (he : ∀ c : K, e (scalar ι c) = scalar ι c)
    (r u : ι) (A : Block ι K) : e A * forward e r u = forward e r u * A := by
  ext x i
  have hx : (e A * forward e r u) x i = (e A * e (single i r 1)) x u := rfl
  rw [hx, ← map_mul, column, map_sum, Matrix.sum_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_mul, he, Matrix.scalar_apply, ← Matrix.smul_eq_diagonal_mul, Matrix.smul_apply,
    smul_eq_mul, mul_comm]
  rfl

theorem backward_forward (r k u : ι) (hne : e (single r r 1) k u ≠ 0) :
    backward e r k u * forward e r u = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [backward, forward, Matrix.of_apply, mul_assoc, ← Finset.mul_sum]
  rw [← Matrix.mul_apply, ← map_mul]
  by_cases h : i = j
  · subst j
    rw [single_mul_single_same, mul_one, inv_mul_cancel₀ hne, ite_eq_left rfl]
  · rw [single_mul_single_of_ne _ _ _ _ h, map_zero, Matrix.zero_apply, mul_zero,
      ite_eq_right h]

theorem inner [Nonempty ι] (he : ∀ c : K, e (scalar ι c) = scalar ι c) :
    ∃ u : (Block ι K)ˣ, ∀ A, e A = (u : Block ι K) * A * (↑u⁻¹ : Block ι K) := by
  obtain ⟨r⟩ := ‹Nonempty ι›
  have hn : e (single r r 1) ≠ 0 := by
    intro h
    have h₀ := congrArg (fun A : Block ι K => A r r) (e.map_eq_zero_iff.mp h)
    simp at h₀
  rw [Ne, ← Matrix.ext_iff] at hn
  push Not at hn
  obtain ⟨k,u,hu⟩ := hn
  let U := Units.mkOfMulEqOne (forward e r u) (backward e r k u)
    (mul_eq_one_comm.mp (backward_forward e r k u hu))
  refine ⟨U, fun A => ?_⟩
  have ht : e A * (U : Block ι K) = (U : Block ι K) * A := intertwines e he r u A
  rw [← ht, mul_assoc, Units.mul_inv, mul_one]

end GI.FiniteAlgebra.InnerMatrix
