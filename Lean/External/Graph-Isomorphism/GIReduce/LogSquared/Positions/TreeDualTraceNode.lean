module

public import GIReduce.LogSquared.Positions.TreeDualTraceCalls

@[expose] public section

/-!
# Sum the exact costs of a node over the events of the same execution
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear
open FrameTree FrameTree.Levels
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y]
    {z : Limits} {v : Instance p Y z} {D : Setup v}

variable {m : Meter} {C : ℕ} (c : Charges v D)

structure Within (m : Meter) (C : ℕ) : Prop where
  enter : v.d^2 ≤ C * m.price (.enter v)
  terminal : ∀ g, c.terminal g ≤ C * m.price (.terminal v g)
  residual : ∀ g he, c.residual g he ≤ C * m.price (.residual v g)

variable (main : CFSG) (a : Endpoints v D) (f : D.Smaller v) (below : Descending v D)

omit [Fintype Y] [DecidableEq Y] in
private theorem sum_flat {I : Type} (l : List I) (calls : I → List (Event p Y z))
    (cost : I → ℕ) (h : ∀ i, cost i ≤ C * m.total (calls i)) :
    (l.map cost).sum ≤ C * m.total (l.flatMap calls) := by
  induction l with
  | nil => exact Nat.zero_le _
  | cons i l ih =>
    rw [List.map_cons,List.sum_cons,List.flatMap_cons,Meter.total,List.map_append,
      List.sum_append,Nat.mul_add]
    exact Nat.add_le_add (h i) ih

theorem node_bound (hp : 0 < v.d) (h : Within c m C)
    (ih : ∀ j hd hr, below j hd hr ≤ C * m.total (f j hd hr).log.events) :
    c.node main a f below ≤ C * m.total (D.exactRun v a main hp f).log.events := by
  rw [guarded_events,Meter.total,List.map_cons,List.sum_cons,Nat.mul_add]
  refine Nat.add_le_add h.enter (sum_flat _ _ _ ?_)
  rintro ⟨⟨g | (j | l),hj⟩,hk⟩
  · exact (h.terminal g).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ 0))
  · exact ih j (hj.1.trans (D.U.size v).le) hj.2
  · exact (h.residual l hk.2).trans (Nat.mul_le_mul_left _ (Nat.le_add_right _ 0))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

