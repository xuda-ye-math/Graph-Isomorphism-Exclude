module

public import GIReduce.Auxiliary.SingleExponential.Forest.Order

@[expose] public section

/-!
# Deterministic choices among the top classes

Scan the same list of top vertices for each possible obstruction.
When all tests pass, the corresponding statement holds for every
vertex. Otherwise the head of the filtered list determines the cut.
-/

noncomputable section
namespace GI.Auxiliary.SingleExponential.Forest

open Recursion
open scoped Classical

variable {q : Instance} (x : Frame history q) (p : Top x → Prop)

def failures := (Order.entries q (Top x)).filter fun u => decide (¬p u)

theorem failed (h : failures x p ≠ []) : ¬p ((failures x p).head h) :=
  of_decide_eq_true (List.mem_filter.mp (List.head_mem h)).2

theorem passed (h : failures x p = []) : ∀ u, p u := by
  intro u
  by_contra hn
  exact List.ne_nil_of_mem (List.mem_filter.mpr
    ⟨Order.full q (Top x) u,decide_eq_true hn⟩) h

variable {x} (R : Crown x) (u : Top x)

def Small := 12 * (R.area u).card ≤ q.degree

def broad (h : ¬R.Thin u) := unchanged x _ (R.broad_step u h)

theorem mem_broad (h : ¬R.Thin u) (g : x.K) :
    g.val ∈ (broad R u h).L ↔
      ∀ a ∈ TreeOrder.children q (tree x) u.val, regions q.X (q.π g.val) a = a := by
  change (group x).subtype (actionEquiv x g) ∈ (R.project u).ker.map (group x).subtype ↔ _
  rw [Subgroup.mem_map_iff_mem (group x).subtype_injective,R.in_ker]
  simp only [TreeOrder.child,move_eq]
  rfl

end GI.Auxiliary.SingleExponential.Forest
