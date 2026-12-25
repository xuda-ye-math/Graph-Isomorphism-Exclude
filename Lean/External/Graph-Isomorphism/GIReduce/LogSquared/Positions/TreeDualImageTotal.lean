module

public import GIReduce.LogSquared.Positions.TreeDualImageSolve

@[expose] public section

/-!
# Restore the entire answer and sum visits over the adaptive trace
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
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport FrameTree.Levels
variable {p r W u m : ℕ} [Fact p.Prime] {α Z : Type}
    (l : Level p r W u Z α m)
    [Fintype (Supported l.B)] [Fintype Z] [DecidableEq Z] (hr : 0 < r) (K : PanelKit p)

def Level.resolve : α :=
  l.round.program.run (fun i => l.solve i hr K)

def Level.visited :=
  l.round.program.requests (fun i => l.solve i hr K)

def Level.totalVisits :=
  ((l.visited hr K).map (fun i => ((l.calls i hr K).map (l.cost i hr K)).sum)).sum

theorem Level.totalVisits_le :
    l.totalVisits hr K ≤ m^2 * 2^(65*u + entryRate smallRate * (W + (terminalRadius r W)^2)) := by
  let e := entryRate smallRate * (W + (terminalRadius r W)^2)
  have h : ∀ i ∈ l.visited hr K, ((l.calls i hr K).map (l.cost i hr K)).sum ≤
      l.round.dim i ^ 2 * 2^(65*u + e) := by
    intro i _
    refine (l.cost_bound i hr K).trans_eq ?_
    rw [mul_left_comm,pow_add]
  unfold Level.totalVisits
  refine (List.sum_le_sum h).trans ?_
  rw [List.sum_map_mul_right]
  exact Nat.mul_le_mul_right _ ((sum_squares _ _).trans
    (Nat.pow_le_pow_left (l.round.bound _) 2))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

