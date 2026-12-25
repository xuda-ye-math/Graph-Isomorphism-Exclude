module

public import GITheory.Algebra.Finite.RadicalPowers
public import Mathlib.RingTheory.SimpleModule.WedderburnArtin
public import Mathlib.RingTheory.LittleWedderburn

@[expose] public section

/-!
# Abstract matrix blocks and partial inverses

Finite-dimensional semisimple algebras over finite fields have finite
matrix blocks over fields, with the expected dimension formula. The
existence of an inner inverse follows directly from a complement of a
principal left ideal. The cutting algorithm can thus use a linear solve
without constructing a matrix-block isomorphism.
-/

namespace GI.FiniteAlgebra

open Module

universe u v

theorem inner_inverse {A : Type*} [Ring A] [IsSemisimpleRing A] (x : A) :
    ∃ y : A, x * y * x = x := by
  let I := Ideal.span {x}
  obtain ⟨J,h⟩ := exists_isCompl I
  let P := I.projectionOnto J h
  obtain ⟨y,hy⟩ := Ideal.mem_span_singleton'.mp (P 1).property
  have he : (P x).val = x := congrArg Subtype.val
    (Submodule.projectionOnto_apply_of_mem_left h (Ideal.mem_span_singleton_self x))
  have hs : (P (x * 1)).val = x * (P 1).val := congrArg Subtype.val (P.map_smul x 1)
  refine ⟨y, ?_⟩
  rw [mul_assoc, hy, ← hs, mul_one, he]

variable (F : Type v) [Field F] [Finite F] (B : Type u) [Ring B] [Algebra F B]
    [Module.Finite F B]

theorem finite_blocks [IsSemisimpleRing B] :
    ∃ (n : ℕ) (D : Fin n → Type u) (d : Fin n → ℕ) (_ : ∀ i, Field (D i))
      (_ : ∀ i, Algebra F (D i)) (_ : ∀ i, Finite (D i)),
      (∀ i, NeZero (d i)) ∧
      Nonempty (B ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) ∧
      finrank F B = ∑ i, d i ^ 2 * finrank F (D i) := by
  obtain ⟨n,D,d,hD,hA,hf,hd,⟨e⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite F B
  let hfin : ∀ i, Finite (D i) := fun _ => Module.finite_of_finite F
  refine ⟨n,D,d,fun i => littleWedderburn (D i),hA,hfin,hd,⟨e⟩,?_⟩
  rw [e.toLinearEquiv.finrank_eq, finrank_pi_fintype]
  simp only [finrank_matrix, Fintype.card_fin, pow_two]

theorem quotient_blocks :
    ∃ (n : ℕ) (D : Fin n → Type u) (d : Fin n → ℕ) (_ : ∀ i, Field (D i))
      (_ : ∀ i, Algebra F (D i)) (_ : ∀ i, Finite (D i)),
      (∀ i, NeZero (d i)) ∧
      Nonempty ((B ⧸ Ring.jacobson B) ≃ₐ[F] Π i, Matrix (Fin (d i)) (Fin (d i)) (D i)) ∧
      finrank F (B ⧸ Ring.jacobson B) = ∑ i, d i ^ 2 * finrank F (D i) := by
  let := IsArtinianRing.of_finite F B
  exact finite_blocks F (B ⧸ Ring.jacobson B)

end GI.FiniteAlgebra
