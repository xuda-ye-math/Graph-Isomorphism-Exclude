module

public import GIReduce.Algebra.Finite.Solve

@[expose] public section

/-!
# Reading a supplied finite-index basis

A basis stores a pair of mutually inverse maps. Read them directly,
using an explicit one-coordinate vector of finite support for each
basis element. The resulting rows and tests agree with the abstract
basis constructor.
-/

namespace GI.FiniteAlgebra.Coordinates

open Module

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

def delta (i : Fin n) : Fin n →₀ K :=
  ⟨{i},fun j => if j = i then 1 else 0,fun j => by
    by_cases h : j = i <;> simp [h]⟩

theorem delta_eq (i : Fin n) : delta (K := K) i = Finsupp.single i 1 := by
  ext j
  by_cases h : j = i
  · subst j
    simp [delta]
  · simp [delta,h,Finsupp.single_eq_of_ne h]

variable (b : Basis (Fin n) K V)

def row (i : Fin n) : V := b.repr.invFun (delta i)

theorem row_eq : row b = b := by
  funext i
  change b.repr.symm (delta i) = _
  rw [delta_eq,Basis.repr_symm_single,one_smul]

def probe (i : Fin n) : V →ₗ[K] K where
  toFun v := (b.repr.toLinearMap.toFun v).toFun i
  map_add' x y := map_add (b.coord i) x y
  map_smul' c x := map_smul (b.coord i) c x

theorem probe_eq : probe b = b.coord := rfl

def readBasis : Coordinates K V where
  gens := (List.finRange n).map (row b)
  tests := (List.finRange n).map (probe b)
  spans := by rw [row_eq]; exact rowSpan_basis b
  separates v h := (fromBasis b).separates v h

theorem readBasis_eq : readBasis b = fromBasis b := by
  unfold readBasis fromBasis
  congr 1
  rw [row_eq]

theorem readBasis_lengths :
    (readBasis b).gens.length = n ∧ (readBasis b).tests.length = n := by
  simp [readBasis]

end GI.FiniteAlgebra.Coordinates
