module

public import GIReduce.Algebra.Finite.Cost.Rows.Eliminate
public import GIReduce.Algebra.Finite.Solve

@[expose] public section

/-!
# Costed solutions of linear equations

Find the first kernel row with a nonzero augmentation coordinate.
Normalize that row and return its vector component. This last scan
is reused for projection lifts with their own probe dialogue.
-/

namespace GI.FiniteAlgebra.RowProgram

variable {K V W : Type*} [Field K] [DecidableEq K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]

def finish (xs : List (K × V)) : Plan K (K × V) (Option V) :=
  (pivot Prod.fst xs).bind fun
    | none => .done none
    | some x =>
      .ask (.inv x.1) fun a =>
      .ask (.scale a.down x) fun v => .done (some v.down.2)

theorem finish_run (xs : List (K × V)) :
    (finish xs).run service =
      (xs.find? fun x => decide (x.1 ≠ 0)).map fun x => x.1⁻¹ • x.2 := by
  rw [finish,Query.run_bind,pivot_run]
  cases xs.find? (fun x => decide (x.1 ≠ 0)) <;> rfl

theorem finish_units (xs : List (K × V)) : units (finish xs) ≤ 2*xs.length+2 := by
  rw [finish,units_bind]
  refine Nat.add_le_add (pivot_units _ _) ?_
  split
  · exact Nat.zero_le _
  · exact le_rfl

omit [DecidableEq K] in
theorem augmented_length (a : Coordinates K V) : a.augmented.length = a.gens.length+1 := by
  simp [Coordinates.augmented]

variable (a : Coordinates K V) (d : Coordinates K W) (T : V →ₗ[K] W) (b : W)

def solve : Plan K (K × V) (Option V) :=
  (kernel a.augmented (d.tests.map fun (c : W →ₗ[K] K) => ⇑(c.comp (Coordinates.homogeneous T b)))).bind finish

def solveUnits (g t : ℕ) := (5*(g+1)+3)*t + (2*(g+1)+2)

theorem solve_run : (solve a d T b).run service = a.solve d T b := by
  rw [solve,Query.run_bind,kernel_run,finish_run]
  rfl

theorem solve_units : units (solve a d T b) ≤ solveUnits a.gens.length d.tests.length := by
  rw [solve,units_bind,kernel_run,solveUnits]
  refine Nat.add_le_add ?_ ?_
  · apply (kernel_units _ _).trans
    rw [augmented_length,List.length_map]
  · apply (finish_units _).trans
    rw [kernelRows_length,augmented_length]

end GI.FiniteAlgebra.RowProgram
