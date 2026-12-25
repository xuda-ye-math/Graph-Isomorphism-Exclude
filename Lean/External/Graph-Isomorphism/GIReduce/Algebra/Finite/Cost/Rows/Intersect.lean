module

public import GIReduce.Algebra.Finite.Cost.Rows.Normalize
public import GIReduce.Algebra.Finite.Cost.Rows.Equations
public import GIReduce.Algebra.Finite.RowSpace

@[expose] public section

/-!
# Intersection by composed quotient probes

Each equation strips pivots from the input before reading one
coordinate. The count includes a fresh reduction on every evaluation.
-/

namespace GI.FiniteAlgebra.RowProgram

open Transport

variable {K V : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    (a : Coordinates K V) (rs ts : List V)

def observe (c : V →ₗ[K] K) (x : V) : Plan K V K :=
  (normalize ts x a.tests).bind fun v =>
  .ask (.probe c v) fun z => .done z.down

def observationUnits (r t : ℕ) := (7*r+9)*t + 1

theorem observe_spec (c : V →ₗ[K] K) (x : V) :
    (observe a ts c x).run service = c (reduceRows ts a.tests x) ∧
    units (observe a ts c x) ≤ observationUnits ts.length a.tests.length := by
  rw [observe,Query.run_bind,normalize_run,units_bind]
  exact ⟨rfl,Nat.add_le_add_right (normalize_units ts x a.tests) _⟩

def intersection : Plan K V (List V) :=
  direct.eliminate (fun c : V →ₗ[K] K => ⇑(c.comp (reduceRows ts a.tests)))
    (observe a ts) rs a.tests

def intersectionUnits (r s t : ℕ) := (5*r+3)*t*observationUnits s t

theorem intersection_spec :
    (intersection a rs ts).run service = RowSpace.intersect a rs ts ∧
    units (intersection a rs ts) ≤ intersectionUnits rs.length ts.length a.tests.length :=
  direct.eliminate_spec (fun c : V →ₗ[K] K => ⇑(c.comp (reduceRows ts a.tests)))
    (observe a ts) rs a.tests (Nat.succ_pos _) (fun c _ => observe_spec a ts c)

end GI.FiniteAlgebra.RowProgram
