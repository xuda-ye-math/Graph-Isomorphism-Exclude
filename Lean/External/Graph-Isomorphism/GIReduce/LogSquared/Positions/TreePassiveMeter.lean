module

public import GIReduce.LogSquared.Positions.TreePassivePass

@[expose] public section

/-!
# Independent charges for nodes, terminal visits and residual calls
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
variable {p : ℕ} [Fact p.Prime] {Y : Type} {z : Limits}

structure Meter where
  base : ℕ
  enter : ℕ
  leaf : ℕ
  gap : ℕ

variable (m : Meter)

def Meter.factor (z : Limits) := m.enter + 2^z.M * m.leaf + m.gap

def Meter.price : Event p Y z → ℕ
  | .enter v => m.enter * v.weight m.base
  | .terminal v _ => m.leaf * v.weight m.base
  | .residual v _ => m.gap * v.weight m.base

def Meter.total (l : List (Event p Y z)) := (l.map m.price).sum

theorem Meter.flat {J : Type} (l : List J) (events : J → List (Event p Y z))
    (b : J → ℕ) (hb : ∀ j, m.total (events j) ≤ b j) :
    m.total (l.flatMap events) ≤ (l.map b).sum := by
  induction l with
  | nil => exact le_rfl
  | cons j l ih =>
    rw [List.flatMap_cons,Meter.total,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (hb j) ih

theorem repeated {J : Type} (l : List J) (b : ℕ) :
    (l.map (fun _ => b)).sum = l.length * b := by
  induction l with
  | nil => simp
  | cons j l ih => rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,add_comm]

end Passive

end Mixed
end GI.LogSquared.Positions
end

