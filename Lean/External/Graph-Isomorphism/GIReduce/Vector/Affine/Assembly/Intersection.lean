module

public import GIReduce.Bound.Window.Direct
public import GITheory.Table.ColorSwaps
public import GIReduce.Algebra.Finite.Additive

@[expose] public section

/-!
# Intersecting two arbitrary permutation cosets on a short domain

The formal composition parameter of the ambient symmetric group is
the domain size itself. The cost of the unrestricted binary string
solver will instead be bounded using the actual domain size.
-/

namespace GI.Vector.Affine.Short

open GI.Faithful GI.FiniteAlgebra.Transport

structure Engine where
  algorithm : Window.Solver
  correct : algorithm.Correct

def ambient (n : ℕ) : Numbered n n (Perm n) where
  action := MonoidHom.id _
  injective := Function.injective_id
  gens := Tables.swaps n
  generated := Tables.swaps_generate _
  classBound := GammaHat.perm (by rw [Fintype.card_fin])

variable {n : ℕ} (s t : GeneratorCoset (Perm n))

def query := (ambient n).request s t

variable (E : Engine)

def run : Option (GeneratorCoset (Perm n)) × ℕ :=
  let y := Window.apply E.algorithm 1 (query s t)
  ((ambient n).recover y.1,y.2)

theorem exact : answers (run s t E).1 = s.solutions ∩ t.solutions :=
  (ambient n).recover_exact _ _ _ (Window.correct _ _ _ E.correct)

theorem task_width : (Window.task (query s t)).n = n*n := rfl

theorem task_generators : (Window.task (query s t)).gens.length ≤ 2*(n*n) :=
  Window.task_length _

theorem bound {c : ℕ} (hc : E.algorithm.Priced c) :
    (run s t E).2 ≤ (Window.task (query s t)).bound c + Window.localWork 1 (query s t) :=
  Nat.add_le_add_right (hc _) _

end GI.Vector.Affine.Short
