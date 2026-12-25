module

public import GITheory.Auxiliary.Residue.Products
public import GITheory.Auxiliary.Radical.Derivation

@[expose] public section

/-!
# Two consecutive radical powers

Layer number zero starts with congruence modulo the radical.
The next ideal absorbs a factor in the radical on either side.
-/

noncomputable section

namespace GI.Auxiliary.Radical

open Module MulOpposite GI.FiniteAlgebra GI.Auxiliary.Residue

variable {F M : Type*} [Field F] [Ring M] [Algebra F M]

abbrev W (M : Type*) [Ring M] := M ⧸ Ring.jacobson M

def bar (F : Type*) [Field F] [Algebra F M] : M →ₐ[F] W M :=
  Ideal.Quotient.mkₐ F (Ring.jacobson M)

theorem bar_eq {x y : M} : bar F x = bar F y ↔ x-y ∈ Ring.jacobson M := Ideal.Quotient.eq

theorem bar_zero {x : M} : bar F x = 0 ↔ x ∈ Ring.jacobson M :=
  Ideal.Quotient.eq_zero_iff_mem

theorem bar_surjective : Function.Surjective (bar (M := M) F) :=
  Ideal.Quotient.mkₐ_surjective F _

structure Layer (F M : Type*) [Field F] [Ring M] [Algebra F M] where
  first : Subalgebra F M
  second : Subalgebra F M
  index : ℕ

namespace Layer

variable (L : Layer F M)

abbrev I := (Ring.jacobson M)^(L.index+1)
abbrev K := (Ring.jacobson M)^(L.index+2)

abbrev before := Ideal.Quotient.mkₐ F L.I
abbrev after := Ideal.Quotient.mkₐ F L.K

theorem before_eq {x y : M} : L.before x = L.before y ↔ x-y ∈ L.I := Ideal.Quotient.eq
theorem after_eq {x y : M} : L.after x = L.after y ↔ x-y ∈ L.K := Ideal.Quotient.eq

theorem deep : L.I ≤ Ring.jacobson M := Ideal.pow_le_self (Nat.succ_ne_zero _)
theorem lower : L.K ≤ L.I := Ideal.pow_le_pow_right (Nat.le_succ _)

theorem left {x y : M} (hx : x ∈ Ring.jacobson M) (hy : y ∈ L.I) : x*y ∈ L.K := by
  rw [K,Submodule.pow_succ' _ (Nat.succ_ne_zero _)]
  exact Ideal.mul_mem_mul hx hy

theorem right {x y : M} (hx : x ∈ L.I) (hy : y ∈ Ring.jacobson M) : x*y ∈ L.K := by
  rw [K,Submodule.pow_succ]
  exact Ideal.mul_mem_mul hx hy

theorem project {x y : M} (h : L.before x = L.before y) : bar F x = bar F y :=
  bar_eq.mpr (L.deep (L.before_eq.mp h))

theorem forget {x y : M} (h : L.after x = L.after y) : L.before x = L.before y :=
  L.before_eq.mpr (L.lower (L.after_eq.mp h))

abbrev U := L.I.restrictScalars F

def lowerSpace : Submodule F L.U :=
  (L.K.restrictScalars F).comap L.U.subtype

end Layer

end GI.Auxiliary.Radical
