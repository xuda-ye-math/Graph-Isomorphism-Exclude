module

public import Isomorphism.First.Enumeration.Large.First
public import Isomorphism.First.Quartic.Large.Second.Compile
public import GIReduce.Bound.Enumeration.Exact.Passes

@[expose] public section

/-!
# The shared exact-frame block on the enumeration stack

The second block already admits every compact intermediate presentation.
The first block now runs from the smaller threshold. Both use the same
ordinary program, projection code and short packet representation.
-/

noncomputable section

namespace GI.Enumeration.Large

open GI.Faithful.Ordinary (Rules)
open GI.Quartic.Large (Solvers Projections ShortBlock TopProgram firstPlan secondPlan
  first_sized first_correct second_correct blocks)
open GI.Graph.FirstPlans.Alternative.Promoted (prefixSelector)

variable {c : Rules} {k : ℕ} (A : Solvers c) (e : ℕ) (layers : Bound.Monomial)
    (P : Projections c)

def structural (d : ℕ) (hd : 5 ≤ d) :=
  (Exact.passes hd (prefixSelector.choose hd) (A d hd) e layers (P d hd)).expansion hd

theorem expansion_eq :
    ordinary (firstPlan A e layers) (secondPlan A e layers P) e = structural A e layers P := rfl

variable (ha : ∀ d hd, (A d hd).Correct) (hp : ∀ d hd, (P d hd).Correct)
    (C : ShortBlock k A) (B : TopProgram k P)

def exactAlgorithm : Algorithm k (structural A e layers P) :=
  combine (first C e layers) (C.second e layers hp B) e (first_sized A e layers)
    (first_correct A e layers ha) (second_correct A e layers P ha hp)

variable (work : ∀ d hd, Exact.Priced (A d hd))
    (proj : ∀ d hd, ProjectionPriced (P d hd) layers) (b : ℕ)

/-- The constants are chosen before the input, its degree and all generated questions. -/
def exactIntersections : Table.Intersections k :=
  (exactAlgorithm A e layers P ha hp C B).intersections b
    (fun d hd => Passes.correct _ hd (Exact.correct hd (prefixSelector.choose hd)
      (A d hd) e layers (P d hd) (ha d hd) (hp d hd)))
    (fun d hd => Passes.priced _ hd (Exact.priced hd (prefixSelector.choose hd)
      (A d hd) e layers (P d hd) (work d hd) (hp d hd) (proj d hd)))

theorem exact_program :
    (exactIntersections A e layers P ha hp C B work proj b).program =
      program k (blocks k (first C e layers).code (C.second e layers hp B).code) := rfl

end GI.Enumeration.Large
