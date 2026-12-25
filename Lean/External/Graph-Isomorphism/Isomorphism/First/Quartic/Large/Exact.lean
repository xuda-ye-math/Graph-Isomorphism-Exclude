module

public import Isomorphism.First.Quartic.Large.Combine
public import GIReduce.Bound.Quartic.Exact.Services

@[expose] public section

/-!
# Exact frames for the two ordinary blocks

The same solver is called on a promoted terminal frame and on a whole
cover. Every intermediate request is a compact internal presentation.
Its conversion charge pays for its degree before the second call.
-/

noncomputable section

namespace GI.Quartic.Large

open GI.Faithful.Ordinary (Rules)
open GI.Graph.FirstPlans.Alternative.Promoted (prefixSelector degree_charge)

abbrev Solvers (c : Rules) := ∀ d, 5 ≤ d → Faithful.Ordinary.Exact.Solver c d
abbrev Projections (c : Rules) := ∀ d, 5 ≤ d → Faithful.Projection d c.index

variable {c : Rules} {k : ℕ} (A : Solvers c) (e : ℕ) (layers : Bound.Monomial)
    (P : Projections c)

def firstPlan : FirstPlan (Exact.parameters c e layers) :=
  fun d hd x hs => Exact.firstBody hd (A d hd) e layers (prefixSelector.choose hd x hs) hs.le

def exactServices (d : ℕ) (hd : 5 ≤ d) : Services (Exact.parameters c e layers) d :=
  Exact.services hd (prefixSelector.choose hd) (A d hd) e layers (P d hd)

def secondPlan : SecondPlan (Exact.parameters c e layers) :=
  fun d hd => ((exactServices A e layers P d hd).passes hd).second hd

theorem exact_expansion :
    ordinary (firstPlan A e layers) (secondPlan A e layers P) e =
      structural (exactServices A e layers P) := rfl

theorem first_sized : (firstPlan A e layers).Sized := by
  intro d hd x hs f j hj
  let t := prefixSelector.choose hd x hs
  rw [firstPlan,Exact.firstBody,Query.requests_substitute] at hj
  obtain ⟨z,hz,hj⟩ := List.mem_flatMap.mp hj
  change j ∈ [Exact.asFirst hd e layers t hs.le z] at hj
  obtain rfl := List.mem_singleton.mp hj
  have hc : z.val.internal.Compact := z.val.numbered.internal_compact _ _ _ _ _ _ _ _
  refine ⟨hc,?_⟩
  refine le_trans ?_ (substitution_fee _ _ _ z hz)
  change z.val.internal.degree+2 ≤ z.val.conversionFee e + 0
  exact degree_charge _ _

variable (ha : ∀ d hd, (A d hd).Correct) (hp : ∀ d hd, (P d hd).Correct)

include ha in
theorem first_correct : (firstPlan A e layers).Correct :=
  fun d hd x hs f hf =>
    Exact.firstBody_correct hd (A d hd) e layers (prefixSelector.choose hd x hs) hs.le f
      (ha d hd) (fun j _ => hf j)

include ha hp in
theorem second_correct : (secondPlan A e layers P).Correct := by
  intro d hd x g hg j
  have h := Exact.correct hd (prefixSelector.choose hd) (A d hd) e layers (P d hd)
    (ha d hd) (hp d hd)
  rw [Query.induced,secondPlan,Passes.second,Query.reindex_run]
  exact ((exactServices A e layers P d hd).passes_correct hd h).trivialTop j.val _
    (fun _ _ => hg _)

variable (F : FirstBlock k (firstPlan A e layers)) (R : SecondBlock k (secondPlan A e layers P))

def exactAlgorithm : Algorithm k (structural (exactServices A e layers P)) :=
  combine F R e (first_sized A e layers) (first_correct A e layers ha)
    (second_correct A e layers P ha hp)

/-- The operation exponent and the direct-window exponent need not agree. -/
def exactIntersections (work : ∀ d hd, Exact.Priced (A d hd))
    (proj : ∀ d hd, ProjectionPriced (P d hd) layers) (b : ℕ) : Table.Intersections k :=
  intersections (exactServices A e layers P) (exactAlgorithm A e layers P ha hp F R) b
    (fun d hd => Exact.correct hd _ _ _ _ _ (ha d hd) (hp d hd))
    (fun d hd => Exact.priced hd _ _ _ _ _ (work d hd) (proj d hd))

theorem exact_program (work : ∀ d hd, Exact.Priced (A d hd))
    (proj : ∀ d hd, ProjectionPriced (P d hd) layers) (b : ℕ) :
    (exactIntersections A e layers P ha hp F R work proj b).program =
      program k (blocks k F.code R.code) := rfl

end GI.Quartic.Large
