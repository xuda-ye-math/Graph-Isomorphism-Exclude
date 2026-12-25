module

public import GIReduce.Algebra.Finite.Cost.Rows.Pair
public import GIReduce.Algebra.Finite.Cost.Rows.Intersect
public import GIReduce.Algebra.Finite.Scalar.Carries

@[expose] public section

/-!
# The carrying equations on the scalar operator algebra

Each probe applies the operator to one source row and compares the
result with the target by normal reduction. The mixed dialogue
counts operations on both the algebra and the original vector space.
-/

namespace GI.FiniteAlgebra.RowProgram

variable {K V G : Type*} [Field K] [DecidableEq K] [AddCommGroup V] [Module K V]
    [Group G] (ρ : LinearRight K G V) (a : Coordinates K V) (d : Coordinates K ρ.operators)
    (rs ts : List V)

def carryProbe (z : V × (V →ₗ[K] K)) (T : ρ.operators) : Plan K V K :=
  .ask (.apply T.val z.1) fun y => observe a ts z.2 y.down

def carryEquation (z : V × (V →ₗ[K] K)) : ρ.operators → K :=
  ⇑(z.2.comp ((reduceRows ts a.tests).comp (ρ.evaluate z.1)))

theorem carryProbe_spec (z : V × (V →ₗ[K] K)) (T : ρ.operators) :
    (carryProbe ρ a ts z T).run service = carryEquation ρ a ts z T ∧
    units (carryProbe ρ a ts z T) ≤ observationUnits ts.length a.tests.length + 1 :=
  ⟨(observe_spec a ts z.2 (T.val z.1)).1,
    Nat.succ_le_succ (observe_spec a ts z.2 (T.val z.1)).2⟩

abbrev Combined (K V W : Type*) := Query (Both (K := K) (V := V) (W := W))

def carries : Combined K V ρ.operators (List ρ.operators) :=
  right.eliminate (carryEquation ρ a ts)
    (fun z T => left.forward (carryProbe ρ a ts z T)) d.gens (rs ×ˢ a.tests)

def carryingUnits (g r s t : ℕ) := (5*g+3)*(r*t)*(observationUnits s t + 1)

theorem carries_spec :
    (carries ρ a d rs ts).run pair = ρ.carryRows a d rs ts ∧
    ((carries ρ a d rs ts).requests pair).length ≤
      carryingUnits d.gens.length rs.length ts.length a.tests.length := by
  rw [carryingUnits,← List.length_product]
  refine right.eliminate_spec (carryEquation ρ a ts)
    (fun z T => left.forward (carryProbe ρ a ts z T))
    d.gens (rs ×ˢ a.tests) (Nat.succ_pos _) ?_
  intro z _ T
  rw [Port.forward_run,Port.forward_units]
  exact carryProbe_spec ρ a ts z T

end GI.FiniteAlgebra.RowProgram
