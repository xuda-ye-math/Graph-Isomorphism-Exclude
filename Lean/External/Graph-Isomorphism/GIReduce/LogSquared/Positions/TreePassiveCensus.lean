module

public import GIReduce.LogSquared.Positions.TreePassiveTransfer

@[expose] public section

/-!
# Count dimensions once at entry and concatenate the lists of residual descendants
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open FrameTree FrameTree.Levels
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z : Limits} (v : Instance p Y z)

variable {a E k q : ℕ}

structure Census where
  mass : ℕ
  weight : ℕ
  dimensions : List ℕ

def Census.bill (c : Census) := report c.mass c.weight c.dimensions

abbrev Changes (p : ℕ) [Fact p.Prime] (Y : Type) (z : Limits) :=
  ∀ w : Instance p Y z, Task (named w.P.L w.q.incl) (perm w.q.incl) z.t → List Census

variable (N : Changes p Y z)

def changes : Follow p Y z := fun w t => (N w t).map Census.bill

def Event.children : Event p Y z → List Census
  | .residual w t => N w t
  | _ => []

def Event.dims : Event p Y z → List ℕ
  | .enter w => [w.d]
  | .terminal _ _ => []
  | .residual w t => (N w t).flatMap Census.dimensions

theorem Event.bills (e : Event p Y z) :
    e.next (changes N) = (e.children N).map Census.bill := by
  cases e <;> rfl

theorem Event.dims_cost (e : Event p Y z) :
    squares (e.dims N) = e.work (changes N) := by
  cases e with
  | enter => rfl
  | terminal => rfl
  | residual w t =>
    change squares ((N w t).flatMap Census.dimensions) =
      0 + (((N w t).map Census.bill).map Bill.work).sum
    rw [zero_add]
    exact (bill_sum (N w t) Census.mass Census.weight Census.dimensions).symm

theorem census_cost (l : List (Event p Y z)) :
    squares (l.flatMap (Event.dims N)) = (l.map (Event.work (changes N))).sum := by
  induction l with
  | nil => rfl
  | cons e l ih =>
    rw [List.flatMap_cons,List.map_cons,List.sum_cons,← e.dims_cost N,← ih]
    rw [squares,List.map_append,List.sum_append]
    rfl

end Passive

end Mixed
end GI.LogSquared.Positions
end

