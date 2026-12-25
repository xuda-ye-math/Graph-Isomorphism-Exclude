module

public import Isomorphism.SingleExponential.Stack
public import Isomorphism.First.Enumeration.Large.Entry

@[expose] public section

/-!
# From two implemented services to the paired intersection machine

A single replay program handles both compact presentations. The
projection program and all exponents are chosen outside the binder
for the degree. The structural replies are supplied by closed RAM
programs when running the stack.
-/

noncomputable section
namespace GI.SingleExponential.Large

open GI.Faithful.Ordinary (Rules)
open GI.Quartic.Large (Solvers Entry Projections TopProgram first_sized first_correct second_correct)
open GI.Graph.FirstPlans.Alternative.Promoted (prefixSelector)
open GI.Enumeration.Large (Algorithm structural combine)

variable {c : Rules} {k : ℕ} (A : Solvers c) (Q : Entry.Replay k A)
    (e : ℕ) (layers : Bound.Monomial) (P : Projections c)
    (ha : ∀ d hd, (A d hd).Correct) (hp : ∀ d hd, (P d hd).Correct)
    (B : TopProgram k P)

def byEntry : Algorithm k (structural A e layers P) :=
  combine (Q.source.firstEnumeration e layers)
    (Q.source.second e layers hp B)
    e (first_sized A e layers) (first_correct A e layers ha) (second_correct A e layers P ha hp)

def intersectionsOfEntry (work : ∀ d hd, Exact.Priced (A d hd))
    (proj : ∀ d hd, ProjectionPriced (P d hd) layers) (b : ℕ) : Table.Intersections k :=
  intersections (byEntry A Q e layers P ha hp B) b
    (fun d hd => GI.Enumeration.Passes.correct _ hd
      (GI.Enumeration.Exact.correct hd (prefixSelector.choose hd)
        (A d hd) e layers (P d hd) (ha d hd) (hp d hd)))
    (fun d hd => Passes.priced _ hd (Exact.priced hd (prefixSelector.choose hd)
      (A d hd) e layers (P d hd) (work d hd) (hp d hd) (proj d hd)))

end GI.SingleExponential.Large
