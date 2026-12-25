module

public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section

/-!
# Descending long division over a field

One pass removes a prescribed coefficient whether or not it is zero.
The quotient and the remainder are updated together. The total inverse
of zero makes every update a no-op for the zero divisor.
-/

namespace GI.RAM.Quartic.Factor.Division

noncomputable section

open Polynomial

variable {K : Type} [Field K] (f g : K[X])

def passes : ℕ := f.natDegree + 1 - g.natDegree

def term (r g : K[X]) (j : ℕ) : K[X] :=
  C (r.coeff (g.natDegree + j) * g.leadingCoeff⁻¹) * X ^ j

def update (g : K[X]) (j : ℕ) (s : K[X] × K[X]) : K[X] × K[X] :=
  let z := term s.2 g j
  (s.1 + z, s.2 - g * z)

def state : ℕ → K[X] × K[X]
  | 0 => (0,f)
  | i+1 => update g (passes f g - (i+1)) (state i)

theorem identity (i : ℕ) :
    g * (state f g i).1 + (state f g i).2 = f := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    simp only [state,update,mul_add]
    rw [add_assoc,add_sub_cancel,ih]

theorem zero_divisor (i : ℕ) : state f 0 i = (0,f) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [state,ih,update,term]

theorem quotient_bound (i : ℕ) : (state f g i).1.natDegree ≤ passes f g := by
  induction i with
  | zero => simp [state]
  | succ i ih =>
    simp only [state,update,term]
    exact (natDegree_add_le ..).trans (max_le ih
      ((natDegree_C_mul_X_pow_le ..).trans (Nat.sub_le ..)))

theorem size (i : ℕ) :
    (state f g i).1.natDegree ≤ g.natDegree + passes f g ∧
    (state f g i).2.natDegree ≤ g.natDegree + passes f g := by
  have hq := quotient_bound f g i
  have hr : (state f g i).2 = f - g * (state f g i).1 :=
    eq_sub_of_add_eq' (identity f g i)
  refine ⟨hq.trans (Nat.le_add_left ..),?_⟩
  rw [hr]
  apply (natDegree_sub_le ..).trans
  refine max_le ?_ (natDegree_mul_le.trans (Nat.add_le_add_left hq _))
  unfold passes
  omega

end

end GI.RAM.Quartic.Factor.Division
