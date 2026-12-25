module

public import GITheory.Group.Height.Outer.Geck.Line.Basic
public import GITheory.Group.Height.Outer.Geck.Triangular.Root

@[expose] public section

/-!
# The linear term of a root coordinate

The matrix of the linear term is a nonzero homogeneous element of
the adjoint algebra in characteristic zero. The remaining terms of
a root element are its second and third divided powers.
-/

noncomputable section
namespace GI.Geck.Bruhat

open RootPairing
open scoped Classical

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base}
    {K : Type*} [Field K]
    {k : Type*} [Field k] {s : Specialization K k}
    [Fintype ι] [P.IsReduced] {j : ι}

def simpleGenerator (K : Type*) [Field K] (i : b.support) (minus : Bool) : Mat b K :=
  if minus then F K i else E K i

omit [P.IsReduced] in
theorem simpleGenerator_degree (i : b.support) (minus : Bool) :
    Homogeneous (P.root (source i minus)) (simpleGenerator K i minus) := by
  cases minus
  · exact E_degree i
  simp only [source,ite_true,P.root_reflectionPerm,P.reflection_apply_self]
  exact F_degree i

omit [P.IsReduced] in
theorem simpleGenerator_pivot (i : b.support) (minus : Bool) :
    simpleGenerator K i minus (.inl i) (.inr (source i (!minus))) = 1 := by
  cases minus
  · exact E_pivot i
  exact F_pivot i

theorem simpleGenerator_exp [CharZero K] (i : b.support) (minus : Bool) (a : K) :
    matrix (simpleElement i minus a) =
      1 + a • simpleGenerator K i minus + (a^2/2) • ((simpleGenerator K i minus)^2)
        + (a^3/6) • ((simpleGenerator K i minus)^3) := by
  cases minus
  · exact positive_exp i a
  exact negative_exp i a

namespace Frame

variable (C : Frame b K j)

def generator : Mat b K :=
  matrix C.g.val * simpleGenerator K C.i C.minus * matrix C.g.val⁻¹

theorem generator_degree : Homogeneous (P.root j) C.generator := by
  have he := (moves_of_mem C.g).conj (simpleGenerator_degree (K := K) C.i C.minus)
  rw [P.weylGroup_apply_root,C.hit] at he
  exact he

theorem generator_back :
    matrix C.g.val⁻¹ * C.generator * matrix C.g.val = simpleGenerator K C.i C.minus := by
  rw [generator,← mul_assoc,← mul_assoc,← matrix_mul,inv_mul_cancel,matrix_one,
    one_mul,mul_assoc,← matrix_mul,inv_mul_cancel,matrix_one,mul_one]

theorem generator_ne : C.generator ≠ 0 := by
  intro h
  have he := C.generator_back
  rw [h,mul_zero,zero_mul] at he
  have h1 := simpleGenerator_pivot (K := K) C.i C.minus
  rw [← he,Matrix.zero_apply] at h1
  exact zero_ne_one h1

theorem generator_pow (n : ℕ) :
    matrix C.g.val * (simpleGenerator K C.i C.minus)^n * matrix C.g.val⁻¹ = C.generator^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,mul_one,← matrix_mul,mul_inv_cancel,matrix_one]
  | succ n ih =>
    rw [pow_succ,pow_succ,← ih,generator]
    simp only [mul_assoc]
    rw [← mul_assoc (matrix C.g.val⁻¹),← matrix_mul,inv_mul_cancel,matrix_one,one_mul]

variable [CharZero K]

theorem generator_mem : C.generator ∈ adjoint b K := by
  apply group_adjoint (monomial_le b K C.g.property)
  unfold simpleGenerator
  split
  · exact F_mem _ _
  exact E_mem _ _

theorem expansion (a : K) :
    matrix (C.element a) =
      1 + a • C.generator + (a^2/2) • (C.generator^2) + (a^3/6) • (C.generator^3) := by
  rw [element,matrix_mul,matrix_mul,simpleGenerator_exp]
  simp only [mul_add,add_mul,mul_one,Matrix.mul_smul,Matrix.smul_mul,← matrix_mul,
    mul_inv_cancel,matrix_one,generator_pow]
  rfl

theorem element_exp (a : K) :
    matrix (C.element a) =
      1 + (a • C.generator) + (2:K)⁻¹ • ((a • C.generator)^2) +
        (6:K)⁻¹ • ((a • C.generator)^3) := by
  rw [expansion,smul_pow,smul_pow,smul_smul,smul_smul,div_eq_inv_mul,div_eq_inv_mul]

end Frame
end GI.Geck.Bruhat
