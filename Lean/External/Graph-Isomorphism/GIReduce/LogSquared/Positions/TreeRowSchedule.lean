module

public import GIReduce.LogSquared.Positions.TreeRowShift

@[expose] public section

/-!
# Reachable ordered pairs from a transversal of a subgroup acting trivially on rows
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Batch
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport
variable {G I : Type} [Group G] (W : RightAction G I)

structure Schedule where
  rows : List I
  all : ∀ i, i ∈ rows
  gens : List G
  reps : List G
  covers : Covers (listGroup gens) reps
  fixed : ∀ g ∈ listGroup gens, ∀ i, W.act i g = i

namespace Schedule
variable {W} (D : Schedule W)

theorem same (i : I) (g t : G) (h : g*t⁻¹ ∈ listGroup D.gens) :
    W.act i g = W.act i t := by
  have he := congrArg (fun j => W.act j t) (D.fixed _ h i)
  simpa only [← W.act_mul,inv_mul_cancel_right] using he

variable [DecidableEq I]

def shift (i j : I) := D.reps.find? (fun t => decide (W.act i t = j))

theorem shift_ok {i j : I} {t : G} (h : D.shift i j = some t) : W.act i t = j :=
  by
    unfold shift at h
    have he := List.find?_some h
    exact of_decide_eq_true he

theorem shift_total (i : I) (g : G) : ∃ t, D.shift i (W.act i g) = some t := by
  obtain ⟨t,ht,hg⟩ := D.covers g
  cases h : D.shift i (W.act i g) with
  | none =>
    exact False.elim (List.find?_eq_none.mp h t ht (decide_eq_true (D.same i g t hg).symm))
  | some r => exact ⟨r,rfl⟩

def asks := (D.rows ×ˢ D.rows).filterMap (fun p => (D.shift p.1 p.2).map (fun t => (p.1,t)))

theorem asks_count : D.asks.length ≤ D.rows.length ^ 2 := by
  rw [asks,pow_two,← List.length_product]
  exact List.length_filterMap_le _ _

theorem has_pair (i : I) (g : G) : ∃ t, (i,t) ∈ D.asks ∧ W.act i t = W.act i g := by
  obtain ⟨t,ht⟩ := D.shift_total i g
  refine ⟨t,List.mem_filterMap.mpr ⟨(i,W.act i g),List.mem_product.mpr ⟨D.all _,D.all _⟩,?_⟩,
    D.shift_ok ht⟩
  exact Option.map_eq_some_iff.mpr ⟨t,ht,rfl⟩

end Schedule
end Batch

end Mixed
end GI.LogSquared.Positions
end

