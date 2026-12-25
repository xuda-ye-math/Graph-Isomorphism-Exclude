module

public import GIReduce.Algebra.Finite.Cost.Selector.Roster

@[expose] public section

/-!
# Selecting a minimal candidate using only subgroup membership tests
-/

namespace GI.FiniteAlgebra.Dispatch.Cost.Selector

open PermutationProgram

universe u v w
variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] (N : Frame.{u,v} p P)
    (a : List N.G)

def subset (s t : List N.G) := every (member N.points s) t

def compare (s t : List N.G) : Plan N.G P Bool :=
  (subset N a t).bind fun first =>
    if first then .done true else
    (subset N s t).bind fun second =>
      if second then subset N t s else .done true

def least (xs : List (List N.G)) (s : List N.G) : Plan N.G P Bool :=
  (subset N a s).bind fun trivial =>
    if trivial then .done false else every (compare N a s) xs

def pick (xs : List (List N.G)) : Plan N.G P (List N.G) :=
  (search (least N a xs) xs).bind fun z => .done (z.getD [])

def chief (z : List N.G) (hle : listGroup a ≤ listGroup z) : Query (SeriesReply N z) (List N.G) :=
  (roster N a z hle).bind fun xs => Duplex.right (pick N a xs)

def subsetUnits (d b : ℕ) := d*d * memberUnits d b (d*d)
def compareUnits (d b : ℕ) := subsetUnits d b + (subsetUnits d b + subsetUnits d b)
def leastUnits (d b : ℕ) := subsetUnits d b + b^2*compareUnits d b
def chiefUnits (d b g : ℕ) := rosterUnits d b g + b^2*leastUnits d b

variable [DecidableEq P] {N} {c : Capacity P} {h : ℕ} (e : Fits c N h)
    (ha : a.length ≤ Fintype.card P * Fintype.card P)
    {s t : List N.G} {xs : List (List N.G)}

include e in
theorem subset_spec (hs : s.length ≤ Fintype.card P * Fintype.card P)
    (ht : t.length ≤ Fintype.card P * Fintype.card P) :
    Computes N.π (subset N s t) (N.contains s t) (subsetUnits (Fintype.card P) c.b) :=
  contains_spec N.π _ s t e.points hs ht

include e ha in
theorem compare_spec (hs : s.length ≤ Fintype.card P * Fintype.card P)
    (ht : t.length ≤ Fintype.card P * Fintype.card P) :
    Computes N.π (compare N a s t)
      (N.contains a t || !N.contains s t || N.contains t s)
      (compareUnits (Fintype.card P) c.b) := by
  refine (subset_spec e ha ht).bind ?_
  cases N.contains a t
  · refine (subset_spec e hs ht).bind ?_
    cases N.contains s t
    · exact Computes.ret _ _ _
    · exact subset_spec e ht hs
  · exact Computes.ret _ _ _

include e ha in
theorem least_spec (hs : s.length ≤ Fintype.card P * Fintype.card P)
    (hl : xs.length ≤ c.b^2)
    (hx : ∀ t ∈ xs, t.length ≤ Fintype.card P * Fintype.card P) :
    Computes N.π (least N a xs s) (N.leastTest a xs s)
      (leastUnits (Fintype.card P) c.b) := by
  unfold Frame.leastTest
  refine (subset_spec e ha hs).bind ?_
  cases N.contains a s
  · exact (every_spec xs (fun t ht => compare_spec a e ha hs (hx t ht))).relax
      (Nat.mul_le_mul_right _ hl)
  · exact Computes.ret _ _ _

include e ha in
theorem chief_spec (z : List N.G) (hle : listGroup a ≤ listGroup z)
    (hz : z.length ≤ Fintype.card P * Fintype.card P)
    (hi : (listGroup a).relIndex (listGroup z) ≤ N.dimension^2) :
    Duplex.Uses (seriesService N z) (chief N a z hle) (N.chiefRows a z)
      (chiefUnits (Fintype.card P) c.b c.g) := by
  refine (roster_spec a z hle e ha hz hi).bind ?_
  have hx := N.trials_length a z hi
  rw [Nat.card_eq_fintype_card] at hx
  have hl := hx.1.trans (Nat.pow_le_pow_left (N.dimension_width.trans e.width) 2)
  have ht := search_in_spec (N.trials a z) (fun s hs => least_spec a e ha (hx.2 s hs) hl hx.2)
  exact (((ht.thenRet (·.getD [])).relax (Nat.mul_le_mul_right _ hl)).uses.right _)

end GI.FiniteAlgebra.Dispatch.Cost.Selector
