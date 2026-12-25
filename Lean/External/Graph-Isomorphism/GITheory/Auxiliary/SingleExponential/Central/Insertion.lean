module

public import GITheory.Auxiliary.SingleExponential.Central.Terminal
public import GITheory.Auxiliary.SingleExponential.Central.Kronecker

@[expose] public section

/-!
# Inserting the identity on the reciprocal factor

A single diagonal entry determines the free coefficient of each block.
Cancellation against a nonzero entry of the prescribed matrix then
determines the whole dual block. No trace or division by a dimension
enters the calculation.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central.Insertion

open Matrix
open scoped Kronecker

variable {F P D T : Type} [Field F] [Fintype P] [DecidableEq P]
    [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

def copy (F P D T : Type) [Field F] [DecidableEq P] [DecidableEq D] [DecidableEq T] : Matrix (P × D) ((P × T) × (D × T)) F :=
  Matrix.of fun i j =>
    if i.1 = j.1.1 ∧ i.2 = j.2.1 ∧ j.1.2 = j.2.2 then 1 else 0

variable (S : Matrix (P × D) (P × D) F) (U : Matrix (P × T) (P × T) F)
    (d : GL D F) (t : GL T F)

omit [Fintype T] in
theorem read (a b : P) (i j : D) (x y : T) :
    (S * copy F P D T) (a,i) ((b,x),(j,y)) = S (a,i) (b,j) * (1 : Matrix T T F) x y := by
  simp [Matrix.mul_apply,copy,Fintype.sum_prod_type,Matrix.one_apply,ite_and]

def coefficient (a b : P) := (Terminal.block U a b)ᵀ * t.val

theorem read_coefficient (a b : P) (i j : D) (x y : T) :
    (copy F P D T * U ⊗ₖ (d.val ⊗ₖ t.val)) (a,i) ((b,x),(j,y)) =
      d i j * coefficient U t a b x y := by
  simp [Matrix.mul_apply,copy,Fintype.sum_prod_type,ite_and,
    coefficient,Terminal.block]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  exact mul_left_comm _ _ _

omit [Fintype T] in
theorem injective [Nonempty T] {R : Matrix (P × D) (P × D) F}
    (h : S * copy F P D T = R * copy F P D T) : S = R := by
  obtain ⟨x⟩ := ‹Nonempty T›
  ext ⟨a,i⟩ ⟨b,j⟩
  have e := congrArg (fun M => M (a,i) ((b,x),(j,x))) h
  simpa only [read,Matrix.one_apply_eq,mul_one] using e

theorem entries :
    S * copy F P D T = copy F P D T * U ⊗ₖ (d.val ⊗ₖ t.val) ↔
      ∀ a b : P, ∀ i j : D, ∀ x y : T,
        S (a,i) (b,j) * (1 : Matrix T T F) x y = d i j * coefficient U t a b x y := by
  constructor
  · intro h a b i j x y
    rw [← read,← read_coefficient,h]
  intro h
  ext ⟨a,i⟩ ⟨⟨b,x⟩,⟨j,y⟩⟩
  rw [read,read_coefficient,h]

omit [Fintype P] [DecidableEq P] in
theorem dual (A : Matrix P P F) (a b : P) :
    coefficient (A ⊗ₖ (t⁻¹).valᵀ) t a b = A a b • (1 : Matrix T T F) := by
  have he : (Terminal.block (A ⊗ₖ (t⁻¹).valᵀ) a b)ᵀ = A a b • (t⁻¹).val := by
    ext i j
    rfl
  rw [coefficient,he,Matrix.smul_mul,Units.inv_mul]

theorem lifts (A : Matrix P P F) :
    (A ⊗ₖ d.val) * copy F P D T = copy F P D T * (A ⊗ₖ (t⁻¹).valᵀ) ⊗ₖ (d.val ⊗ₖ t.val) := by
  rw [entries]
  intro a b i j x y
  rw [dual,Matrix.kronecker_apply,Matrix.smul_apply,smul_eq_mul,mul_assoc,mul_left_comm]

theorem nonzero [Nonempty D] : ∃ i j, d i j ≠ 0 := by
  by_contra! h
  exact d.ne_zero (Matrix.ext h)

theorem forced [Nonempty D] [Nonempty T]
    (h : S * copy F P D T = copy F P D T * U ⊗ₖ (d.val ⊗ₖ t.val)) :
    ∃ A : Matrix P P F, S = A ⊗ₖ d.val ∧ U = A ⊗ₖ (t⁻¹).valᵀ := by
  have he := (entries S U d t).mp h
  obtain ⟨x⟩ := ‹Nonempty T›
  let A : Matrix P P F := Matrix.of fun a b => coefficient U t a b x x
  have hs : S = A ⊗ₖ d.val := by
    ext ⟨a,i⟩ ⟨b,j⟩
    simpa only [Matrix.one_apply_eq,mul_one,Matrix.kronecker_apply,A,Matrix.of_apply,
      mul_comm (d i j)] using he a b i j x x
  refine ⟨A,hs,?_⟩
  obtain ⟨i,j,hij⟩ := nonzero d
  let V := A ⊗ₖ (t⁻¹).valᵀ
  have hv := (entries _ _ d t).mp (lifts d t A)
  have hu (a b : P) : coefficient U t a b = coefficient V t a b := by
    ext u v
    apply mul_left_cancel₀ hij
    rw [← he,hs,← hv]
  ext ⟨a,u⟩ ⟨b,v⟩
  have ht := Matrix.transpose_injective ((Units.isUnit t).mul_left_inj.mp (hu a b))
  exact congrArg (fun Z : Matrix T T F => Z u v) ht

end GI.Auxiliary.SingleExponential.Central.Insertion
