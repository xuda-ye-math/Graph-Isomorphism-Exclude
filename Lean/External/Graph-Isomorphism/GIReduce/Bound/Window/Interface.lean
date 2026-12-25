module

public import GIReduce.Bound.Small.Cut

@[expose] public section

/-!
# The full-window binary string problem

All generators act on the same numbered permutation domain. The
input coset is a left coset. A successful result is stored with its
representative inverted, so that its right coset consists of the
inverses of all solutions. This convention keeps the output generator
list unchanged.
-/

namespace GI.Faithful.Window

structure Task where
  n : ℕ
  gens : List (Perm n)
  shift : Perm n
  mark : Fin n → Bool

namespace Task

variable (q : Task)

abbrev Reply := Option (GeneratorCoset (Perm q.n))

def Matches (g : Perm q.n) : Prop := ∀ i, q.mark i = q.mark (g i)

def Valid (r : q.Reply) : Prop :=
  (∀ g, g⁻¹ ∈ (GeneratorCoset.interpret r).solutions ↔
    q.shift⁻¹ * g ∈ listGroup q.gens ∧ q.Matches g) ∧
  ∀ z, r = some z → z.generators.length ≤ 2*q.n*(2*q.n)

theorem matches_inv (g : Perm q.n) : q.Matches g⁻¹ ↔ q.Matches g := by
  constructor
  · intro h i
    simpa using (h (g i)).symm
  intro h i
  simpa using (h (g⁻¹ i)).symm

theorem to_right {r : q.Reply} (hr : q.Valid r) (g : Perm q.n) :
    g ∈ (GeneratorCoset.interpret r).solutions ↔
      g ∈ RightSet (listGroup q.gens) q.shift⁻¹ ∧ q.Matches g := by
  have h := hr.1 g⁻¹
  rw [inv_inv,matches_inv,← mul_inv_rev,Subgroup.inv_mem_iff] at h
  rwa [mem_rightSet,inv_inv]

def setup := 100 * (q.n+1)^6 + 60 * q.gens.length * (q.n+1)^2

def bound (c : ℕ) := q.setup + 2^(c*(Nat.log 2 q.n + 1)^8)

end Task

structure Solver where
  run (q : Task) : q.Reply × ℕ

def Solver.Correct (L : Solver) := ∀ q : Task, q.Valid (L.run q).1

def Solver.Priced (L : Solver) (c : ℕ) := ∀ q, (L.run q).2 ≤ q.bound c

end GI.Faithful.Window
