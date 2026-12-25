module

public import GITheory.Algebra.Finite.TwoCopies
public import GIReduce.Algebra.Finite.RowSpace

@[expose] public section

/-!
# Defining equations of the two-copy algebra

For each block apply the unknown coefficient to each source row and
reduce the resulting vector by the destination rows. Its scalar probes
are homogeneous equations in the entries of the two-copy matrix.
-/

namespace GI.FiniteAlgebra.TwoCopies

open Module

variable {F A V : Type*} [Field F] [Ring A] [Algebra F A] [AddCommGroup V] [Module F V]
  (ρ : A →ₐ[F] End F V) (c : Coordinates F V) (rs ts : List V)

def rows : Fin 2 → List V := ![rs,ts]

def spaces (F : Type*) [Field F] [Module F V] (rs ts : List V) (i : Fin 2) :=
  rowSpan F (rows rs ts i)

abbrev pairAlgebra := comparison ρ (spaces F rs ts)

variable [DecidableEq F]

def probe (i j : Fin 2) (v : V) (l : V →ₗ[F] F) : Square A →ₗ[F] F :=
  let R := reduceRows (rows rs ts i) c.tests
  let eval : End F V →ₗ[F] V := LinearMap.applyₗ v
  l.comp (R.comp (eval.comp (ρ.toLinearMap.comp (Matrix.entryLinearMap F A i j))))

theorem probe_apply (i j : Fin 2) (v : V) (l : V →ₗ[F] F) (M : Square A) :
    probe ρ c rs ts i j v l M =
      l (reduceRows (rows rs ts i) c.tests (ρ (M i j) v)) := rfl

def blockTests (i j : Fin 2) : List (Square A →ₗ[F] F) :=
  ((rows rs ts j) ×ˢ c.tests).map fun z => probe ρ c rs ts i j z.1 z.2

theorem blockTests_length (i j : Fin 2) :
    (blockTests ρ c rs ts i j).length = (rows rs ts j).length * c.tests.length := by
  rw [blockTests, List.length_map, List.length_product]

theorem blockTests_exact (i j : Fin 2) (M : Square A) :
    (∀ l ∈ blockTests ρ c rs ts i j, l M = 0) ↔
      ∀ v ∈ spaces F rs ts j, ρ (M i j) v ∈ spaces F rs ts i := by
  constructor
  · intro h
    have he : spaces F rs ts j ≤ (spaces F rs ts i).comap (ρ (M i j)) := by
      apply Submodule.span_le.mpr
      intro v hv
      apply (Transport.reduceRows_iff c (rows rs ts i) _).mp
      apply c.separates
      intro l hl
      exact h _ (List.mem_map.mpr ⟨(v,l),List.mem_product.mpr ⟨hv,hl⟩,rfl⟩)
    exact fun _ hv => he hv
  · intro h l hl
    obtain ⟨⟨v,t⟩,ht,rfl⟩ := List.mem_map.mp hl
    have hv := h v (row_mem (List.mem_product.mp ht).1)
    rw [probe_apply, (Transport.reduceRows_iff c _ _).mpr hv, map_zero]

def tests : List (Square A →ₗ[F] F) :=
  blockTests ρ c rs ts 0 0 ++ blockTests ρ c rs ts 0 1 ++
  blockTests ρ c rs ts 1 0 ++ blockTests ρ c rs ts 1 1

theorem tests_length :
    (tests ρ c rs ts).length = 2 * (rs.length + ts.length) * c.tests.length := by
  simp only [tests, List.length_append, blockTests_length, rows, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

theorem tests_exact (M : Square A) :
    (∀ l ∈ tests ρ c rs ts, l M = 0) ↔ M ∈ pairAlgebra ρ rs ts := by
  rw [tests, List.forall_mem_append, List.forall_mem_append, List.forall_mem_append,
    blockTests_exact, blockTests_exact, blockTests_exact, blockTests_exact, mem_iff]
  constructor
  · rintro ⟨⟨⟨h₀₀,h₀₁⟩,h₁₀⟩,h₁₁⟩ i j
    fin_cases i <;> fin_cases j
    · exact h₀₀
    · exact h₀₁
    · exact h₁₀
    · exact h₁₁
  · exact fun h => ⟨⟨⟨h 0 0,h 0 1⟩,h 1 0⟩,h 1 1⟩

end GI.FiniteAlgebra.TwoCopies
