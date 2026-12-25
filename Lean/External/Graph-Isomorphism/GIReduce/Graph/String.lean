module

public import GIReduce.Graph.Generators
public import GIReduce.Query
public import GITheory.Graph.LayerInvariant
public import GITheory.Table.Closure

@[expose] public section

/-!
# Adaptive requests for the flag reduction

A string request carries a faithful permutation representation separately
from its action on positions. The reply is a generating list for precisely
the full stabilizer. There is no assumption on the length of the reply in
the correctness argument.
-/

noncomputable section

namespace GI.Graph

/-- A string on a finite domain, with the group and its explicit generators. -/
structure Request (d : ℕ) where
  A : Type
  [group : Group A]
  classBound : GammaHat d A
  generators : Generators A
  P : Type
  [finiteP : Finite P]
  faithful : A →* Equiv.Perm P
  injective : Function.Injective faithful
  X : Type
  [finiteX : Finite X]
  action : RightAction A X
  string : X → ℕ

attribute [instance] Request.group Request.finiteP Request.finiteX

variable {d : ℕ}

abbrev Reply (q : Request d) := Generators (q.action.colorStabilizer q.string)

abbrev StringSolver (d : ℕ) := ∀ q : Request d, Reply q

abbrev Plan (d : ℕ) (α : Type) := Query (Reply (d := d)) α

/-- The supplied generators present exactly the self-match table's solution set. -/
theorem reply_exact (q : Request d) (r : Reply q) :
    (Subgroup.closure ((q.action.colorStabilizer q.string).subtype ''
      {g | g ∈ r.elems}) : Set q.A) =
      Matches q.action (stringTable q.action q.string q.string) := by
  rw [r.closure_subtype, stringTable_self]

/-- A mathematical witness that the service specification is satisfiable.
This performs exhaustive enumeration and has no efficiency guarantee. -/
def enumerateSolver (d : ℕ) : StringSolver d := fun q =>
  let _ := q.classBound.1
  Generators.all _

variable {V : Type} {G : SimpleGraph V} {R : Set V} {k : ℕ}
  (K : Subgroup (Equiv.Perm (explored G R k)))

/-- A faithful action records the old vertices together with the flags. -/
def liftRepresentation :
    liftGroup K →* Equiv.Perm ((explored G R k) ⊕ Flag G R k) :=
  (Equiv.Perm.sumCongrHom _ _).comp ((K.subtype.comp (base K)).prod (flags K))

theorem liftRepresentation_injective : Function.Injective (liftRepresentation K) := by
  intro g h he
  have e := Equiv.Perm.sumCongrHom_injective he
  exact lift_ext (Subtype.ext (congrArg Prod.fst e)) (congrArg (fun p : Equiv.Perm (explored G R k) × Equiv.Perm (Flag G R k) => p.2) e)

/-- After taking the image, retain both sets of vertices. -/
def pairRepresentation :
    pairGroup K →* Equiv.Perm ((explored G R k) ⊕ (frontier G R k)) :=
  (Equiv.Perm.sumCongrHom _ _).comp (pairGroup K).subtype

theorem pairRepresentation_injective : Function.Injective (pairRepresentation K) :=
  Equiv.Perm.sumCongrHom_injective.comp (pairGroup K).subtype_injective

variable {K} [Finite V]

def endpointRequest (h : GammaHat d (liftGroup K)) (s : Generators (liftGroup K)) :
    Request d where
  A := liftGroup K
  classBound := h
  generators := s
  P := (explored G R k) ⊕ Flag G R k
  faithful := liftRepresentation K
  injective := liftRepresentation_injective K
  X := Flag G R k × Flag G R k
  action := orderedPairs (flags K)
  string := endpointString

def colorRequest (h : GammaHat d (liftGroup K)) (s : Generators (equalGroup K)) :
    Request d where
  A := pairGroup K
  classBound := pair_gammaHat K h
  generators := s.image (pairHom K)
  P := (explored G R k) ⊕ (frontier G R k)
  faithful := pairRepresentation K
  injective := pairRepresentation_injective K
  X := frontier G R k
  action := RightAction.ofPerm (newAction K)
  string := vertexString

def edgeRequest (h : GammaHat d (liftGroup K)) (s : Generators (colorGroup K)) :
    Request d where
  A := colorGroup K
  classBound := (pair_gammaHat K h).subgroup (colorGroup K)
  generators := s
  P := (explored G R k) ⊕ (frontier G R k)
  faithful := (pairRepresentation K).comp (colorGroup K).subtype
  injective := (pairRepresentation_injective K).comp (colorGroup K).subtype_injective
  X := (frontier G R k) × (frontier G R k)
  action := orderedPairs (lastAction K)
  string := edgeString

/-- A layer issues exactly three calls. Every subsequent action uses the
full group represented by the preceding reply. -/
def layerPlan (h : GammaHat d (liftGroup (stageGroup G R k)))
    (s : Generators (stageGroup G R k)) : Plan d (Generators (stageGroup G R (k+1))) :=
  .ask (endpointRequest h (liftGenerators le_rfl s)) fun t =>
  .ask (colorRequest h t) fun u =>
  .ask (edgeRequest h u) fun w =>
  .done (Generators.onto w (enlarge G R k) _ (layer_invariant G R k))

theorem layerPlan_count (solver : StringSolver d)
    (h : GammaHat d (liftGroup (stageGroup G R k))) (s : Generators (stageGroup G R k)) :
    ((layerPlan h s).requests solver).length = 3 := rfl

/-- Initial enumeration takes place only on the two roots. -/
def stagePlan (hG : DegreeBound G d) (hR : R.ncard ≤ d) :
    (k : ℕ) → Plan d (Generators (stageGroup G R k))
  | 0 => .done (Generators.all _)
  | k+1 => (stagePlan hG hR k).bind (layerPlan (lift_gammaHat hG (stage_gammaHat hG hR k)))

theorem stagePlan_count (solver : StringSolver d)
    (hG : DegreeBound G d) (hR : R.ncard ≤ d) (k : ℕ) :
    ((stagePlan hG hR k).requests solver).length = 3 * k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stagePlan, Query.requests_bind, List.length_append, ih, layerPlan_count, Nat.mul_succ]

theorem initial_size (hR : R.ncard ≤ 2) : Nat.card (stageGroup G R 0) ≤ 2 := by
  classical
  let := Fintype.ofFinite (explored G R 0)
  refine (stageGroup G R 0).card_le_card_group.trans ?_
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card,
    Nat.card_coe_set_eq, explored_zero]
  exact (Nat.factorial_le hR).trans (by decide)

end GI.Graph
