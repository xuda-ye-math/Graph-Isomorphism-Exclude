module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Independent.Select
public import GIMachine.Quartic.Elimination.Size

@[expose] public section

/-!
# Size and row-operation budgets

Write w for the number of generators times the number of probes
of the original space. The solver has w spanning operators and
w output probes. Each pair gives w equations. We bound the exact
coefficient table, both elimination frames and the reply, separately
from the number of abstract row operations used by elimination.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Intertwiner

open Module GI.FiniteAlgebra
open GI.RAM.Quartic

section

variable {F V : Type} [Field F] [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (a : Coordinates F V) (l : List (End F V × End F V))

def width := a.gens.length * a.tests.length

theorem columns : a.endomorphisms.tests.length = width a := a.end_lengths.2

theorem generators : a.endomorphisms.gens.length = width a :=
  a.end_lengths.1.trans (Nat.mul_comm _ _)

theorem entries : a.endomorphisms.gens.length * (checks a l).length =
    width a * (l.length * width a) := by
  rw [count,columns,generators]

variable [DecidableEq F]

def plan : RowProgram.Plan F (End F V) (List (End F V)) :=
  (RowProgram.kernel a.endomorphisms.gens (tests a l)).bind fun k =>
    RowProgram.extract k a.endomorphisms.tests

theorem plan_run : (plan a l).run RowProgram.service = basis a l := by
  rw [plan,Query.run_bind,RowProgram.kernel_run,RowProgram.extract_run]
  rfl

def rowBudget (w m : ℕ) := (5*w+3)*(m*w) + (7*w+3)*w

theorem units : RowProgram.units (plan a l) ≤ rowBudget (width a) l.length := by
  rw [plan,RowProgram.units_bind,rowBudget]
  apply Nat.add_le_add
  · simpa only [tests,List.length_map,count,generators,columns] using
      RowProgram.kernel_units a.endomorphisms.gens (tests a l)
  · rw [RowProgram.kernel_run]
    simpa only [nullspace,kernelRows_length,generators,columns] using
      RowProgram.extract_units (nullspace a l) a.endomorphisms.tests

end

variable {p : ℕ} [Fact p.Prime] {V : Type} [AddCommGroup V]
    [Module (ZMod p) V] [FiniteDimensional (ZMod p) V]
    (a : Coordinates (ZMod p) V) (l : List (End (ZMod p) V × End (ZMod p) V))

theorem coefficient_length :
    (Elimination.rows (checks a l) a.endomorphisms.gens).length ≤
      Elimination.capacity p (width a) (l.length * width a) := by
  simpa only [count,generators,columns] using
    Elimination.rows_length (checks a l) a.endomorphisms.gens

theorem kernel_length (i : ℕ) :
    (Elimination.stage (checks a l) a.endomorphisms.tests a.endomorphisms.gens i).length ≤
      Elimination.bound p (width a) (l.length * width a) (width a) := by
  simpa only [count,generators,columns] using
    Elimination.stage_bound (checks a l) a.endomorphisms.tests a.endomorphisms.gens i

theorem extraction_length (i : ℕ) :
    (Elimination.stage a.endomorphisms.tests a.endomorphisms.tests (nullspace a l) i).length ≤
      Elimination.bound p (width a) (width a) (width a) := by
  simpa only [nullspace,kernelRows_length,generators,columns] using
    Elimination.stage_bound a.endomorphisms.tests a.endomorphisms.tests (nullspace a l) i

theorem output_length :
    (Elimination.row a.endomorphisms.tests (solve a l)).length ≤ width a + 1 + width a * p := by
  rw [← columns]
  exact Coeff.vector_length a.endomorphisms.tests (fun c => c (solve a l))

end GI.RAM.First.Quartic.Inflation.Affine.Intertwiner
