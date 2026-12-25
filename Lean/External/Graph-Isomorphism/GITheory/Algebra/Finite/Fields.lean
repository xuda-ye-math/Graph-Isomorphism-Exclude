module

public import Mathlib.FieldTheory.Finite.Extension
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.FieldTheory.PrimitiveElement

@[expose] public section

/-!
# Finite-field data and the meaning of its two presentations

A1 permits either structure constants in a prime-field basis or a monic
irreducible polynomial and the powers of one generator. These statements
identify what is represented. The choices of bases and extensions in this
file are mathematical and do not assert a bit complexity.
-/

namespace GI.FiniteAlgebra

open Module Polynomial

section Tables

variable {K A : Type*} [Field K] [Ring A] [Algebra K A] {e : ℕ}

/-- The third coordinate of a structure constant is the output coordinate. -/
noncomputable def mulTable (b : Basis (Fin e) K A) (i j : Fin e) : Fin e → K :=
  b.equivFun (b i * b j)

/-- Multiply from structure constants alone. The sum has exactly `e²` terms. -/
def tableMul (table : Fin e → Fin e → Fin e → K) (x y : Fin e → K) : Fin e → K :=
  ∑ i, ∑ j, (x i * y j) • table i j

theorem tableMul_spec (b : Basis (Fin e) K A) (x y : Fin e → K) :
    tableMul (mulTable b) x y = b.equivFun (b.equivFun.symm x * b.equivFun.symm y) := by
  rw [Basis.equivFun_symm_apply, Basis.equivFun_symm_apply, Finset.sum_mul]
  simp only [Finset.mul_sum, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul, map_sum, map_smul, tableMul, mulTable]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm (x i)]

theorem tableMul_correct (b : Basis (Fin e) K A) (x y : A) :
    tableMul (mulTable b) (b.equivFun x) (b.equivFun y) = b.equivFun (x * y) := by
  rw [tableMul_spec, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

/-- A linear map is determined on the given basis, even if its codomain has
a different dimension. -/
theorem map_from_columns {B : Type*} [AddCommMonoid B] [Module K B]
    (b : Basis (Fin e) K A) (f : A →ₗ[K] B) (x : A) :
    ∑ i, b.equivFun x i • f (b i) = f x := by
  simpa only [Basis.equivFun_apply, map_sum, map_smul] using congrArg f (b.sum_repr x)

end Tables

section FiniteFields

variable (F K L : Type*) [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Finite K] [Finite L]

/-- Power-basis existence in a finite field. -/
noncomputable def fieldBasis : PowerBasis F K := Field.powerBasisOfFiniteOfSeparable F K

variable {F K}

omit [Finite K] in
theorem field_polynomial (b : PowerBasis F K) :
    (minpoly F b.gen).Monic ∧ Irreducible (minpoly F b.gen) ∧
      (minpoly F b.gen).natDegree = finrank F K :=
  ⟨minpoly.monic b.isIntegral_gen, minpoly.irreducible b.isIntegral_gen,
    b.natDegree_minpoly.trans b.finrank.symm⟩

/-- Recover the original field over the common base from its polynomial. -/
noncomputable def fieldFromPolynomial (b : PowerBasis F K) :
    AdjoinRoot (minpoly F b.gen) ≃ₐ[F] K :=
  AdjoinRoot.equiv' _ b (by rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]) (minpoly.aeval _ _)

omit [Finite K] in
/-- A root in the target supplies exactly a base-preserving embedding. -/
theorem embedding_by_root (b : PowerBasis F K) :
    (∃ y : L, aeval y (minpoly F b.gen) = 0) ↔ finrank F K ∣ finrank F L := by
  rw [← nonempty_subtype, ← (b.liftEquiv (S' := L)).nonempty_congr]
  exact FiniteField.nonempty_algHom_iff_finrank_dvd

omit [Finite K] [Finite L] in
theorem embedding_sends_generator (b : PowerBasis F K) (y : L)
    (hy : aeval y (minpoly F b.gen) = 0) :
    b.lift y hy b.gen = y ∧ Function.Injective (b.lift y hy) :=
  ⟨b.lift_gen y hy, (b.lift y hy).injective⟩

/-- A nonzero trace pairing can be witnessed in any prescribed basis. -/
theorem trace_basis_witness {ι : Type*} (b : Basis ι F K) {x : K} (hx : x ≠ 0) :
    ∃ i, Algebra.trace F K (x * b i) ≠ 0 := by
  by_contra! h
  have he : Algebra.traceForm F K x = 0 := by
    apply b.ext
    intro i
    exact h i
  exact hx ((traceForm_nondegenerate F K).1 x (fun y => by rw [he]; rfl))

end FiniteFields

section Extension

variable (F : Type*) [Field F] [Finite F] (p : ℕ) [Fact p.Prime] [CharP F p]
    [Algebra (ZMod p) F] (m : ℕ) [NeZero m]

/-- The abstract target extension has the requested relative degree and
the prime-field degree grows by exactly the requested factor. -/
theorem extension_data :
    finrank F (FiniteField.Extension F p m) = m ∧
    Nat.card (FiniteField.Extension F p m) = Nat.card F ^ m ∧
    finrank (ZMod p) (FiniteField.Extension F p m) = finrank (ZMod p) F * m :=
  ⟨FiniteField.finrank_extension F p m, FiniteField.natCard_extension F p m,
    FiniteField.finrank_zmod_extension F p m⟩

/-- A prime step can use successive relative degrees at most `r` twice,
after the previous steps have consumed a divisor of `m/r`. -/
theorem temporary_degree_bound {e m r a b c : ℕ} (ha : a * r ≤ m) (hr : r ≤ m)
    (hb : b ≤ r) (hc : c ≤ r) : e * a * b * c ≤ e * m ^ 2 := by
  rw [Nat.mul_assoc e a b, Nat.mul_assoc, pow_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul ((Nat.mul_le_mul_left a hb).trans ha) (hc.trans hr))

end Extension
end GI.FiniteAlgebra
