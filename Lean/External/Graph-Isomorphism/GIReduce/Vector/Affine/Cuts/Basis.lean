module

public import GIReduce.Algebra.Finite.Nonunit.Rows
public import GIReduce.Algebra.Finite.Scalar.Operators
public import GIReduce.Algebra.Finite.Transport.End

@[expose] public section

/-!
# Recovering bases and nonzero image vectors

Both selections use the given row representation, including when
the rows and separating tests are redundant.
-/

namespace GI.FiniteAlgebra.Coordinates

open Module

variable {F V : Type*} [Field F] [DecidableEq F]
    [AddCommGroup V] [Module F V] (a : Coordinates F V)

def dimension := (echelon a.gens a.tests).length

theorem dimension_eq : a.dimension = finrank F V := by
  rw [dimension,a.echelon_dimension,a.spans,finrank_top]

theorem dimension_le_probes : a.dimension ≤ a.tests.length := echelon_length _ _

noncomputable def elimBasis : Basis (Fin a.dimension) F V :=
  let he := echelon_correct a.gens a.tests (fun v _ => a.separates v)
  Basis.mk he.2 (((rowSpan_range _).symm.trans (he.1.trans a.spans)).ge)

theorem elimBasis_apply (i : Fin a.dimension) :
    a.elimBasis i = (echelon a.gens a.tests).get i :=
  by rw [elimBasis]; exact Basis.mk_apply _ _ _

def imageVector (T : End F V) (hT : T ≠ 0) : {v : V // v ≠ 0 ∧ v ∈ T.range} := by
  match h : Nonunit.witness a (a.gens.map T) with
  | some x =>
    obtain ⟨hx,hn⟩ := Nonunit.witness_some a h
    refine ⟨x,hn,?_⟩
    obtain ⟨y,_,hy⟩ := List.mem_map.mp hx
    exact ⟨y,hy⟩
  | none =>
    have he := Nonunit.witness_none a h
    rw [rowSpan_image,a.spans,Submodule.map_top] at he
    exact (hT (LinearMap.range_eq_bot.mp he)).elim

end GI.FiniteAlgebra.Coordinates
