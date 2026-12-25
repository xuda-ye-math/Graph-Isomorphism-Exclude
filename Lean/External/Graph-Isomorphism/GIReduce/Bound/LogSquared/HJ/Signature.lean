module

public import Workspace.Degree.Class
public import Workspace.Cited.AlgoPermGroups
public import Workspace.Lang.Lib.Perm
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Algebra.Group.Pointwise.Set.Basic

/-!
# Common signature of the inherited-decomposition string service

The compact bit-machine proof and the separate upstream proof import
these same declarations. They depend only on the language, encodings,
the group class and the real logarithm. A reply on success encodes the
full coset, including its short generating list.
-/

@[expose] public section

namespace GI.Faithful.Window.HJ
open Cited Lang
open scoped Pointwise

/-- The precise ten fields of the root state, with all positions active. -/
def state (n : ℕ) (s : List (Equiv.Perm (Fin n))) (x y : Fin n → ℕ) : Val :=
  .list [.nat n, encGroup s, encFun fun _ : Fin n => 1, encFun x, encFun y,
    .list [], .list [], boolVal false, .nat 2, .nat n]

def answers {n : ℕ} (s : List (Equiv.Perm (Fin n))) (x y : Fin n → ℕ) : Set (Equiv.Perm (Fin n)) :=
  {g | g ∈ gens s ∧ ∀ i ∈ (Set.univ : Set (Fin n)), y (g i) = x i}

def canonical {n : ℕ} (u : Val) (A : Set (Equiv.Perm (Fin n))) : Prop :=
  (u = .list [] ∧ A = ∅) ∨ ∃ (x : Equiv.Perm (Fin n)) (gs : List (Equiv.Perm (Fin n))),
    u = .list [encPerm x, encGroup gs] ∧ gs.length ≤ n ^ 2 ∧
    (Equiv.refl (Fin n)).permCongrHom '' A = x • (gens gs : Set (Equiv.Perm (Fin n)))

def Strings (P : Program) (f : ℕ) : Prop :=
  ∃ (a : ℝ) (K m : ℕ), 0 ≤ a ∧ ∀ (D n : ℕ) (s : List (Equiv.Perm (Fin n))) (x y : Fin n → ℕ),
    6 ≤ D → s.length ≤ n ^ 2 → Degree.GammaHat D (Cited.gens s) →
    (∀ i, x i < 2*n ∧ y i < 2*n) →
    FunAll P f (.list [.nat D, state n s x y]) fun v cost =>
      canonical v (answers s x y) ∧
      (cost : ℝ) ≤ Real.exp (a * Real.log ((n:ℝ)+2) * Real.log ((D:ℝ)+2)) * K *
        (((state n s x y).wt:ℝ) + 1)^m

end GI.Faithful.Window.HJ
