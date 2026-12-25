module

public import GIReduce.LogSquared.Positions.TreeDualImageEnumerate

@[expose] public section

/-!
# Restore the requested answer and charge all visits over the active translates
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
variable {p : ℕ} [Fact p.Prime] {α : Type} {r W u m : ℕ} {Z : Type} (l : Level p r W u Z α m) (i : l.round.index)

local notation "request" => l.round.task i
local notation "projection" => actual (childRead l.pieces (l.round.task i))


variable [Fintype (Supported l.B)] [Fintype Z] [DecidableEq Z] (hr : 0 < r) (K : PanelKit p)

def Level.trial (g : (request).H) :=
  l.finish i hr (Scan.branch request projection (l.enumerate i) g) K

def Level.reply (g : (request).H) : translates request projection g :=
  (l.trial i hr K g).1.result

def Level.solve : l.round.answer i :=
  (request).restore (((l.enumerate i).plan.run (l.reply i hr K)).result)

def Level.calls :=
  (l.enumerate i).plan.requests (l.reply i hr K)

theorem Level.call_bound : (l.calls i hr K).length ≤ 2^(65*u) :=
  (l.enumerate i).bound _

def Level.cost (g : (request).H) := squares (l.trial i hr K g).2

theorem Level.cost_bound :
    ((l.calls i hr K).map (l.cost i hr K)).sum ≤
      2^(65*u) * (l.round.dim i ^ 2 * 2^(entryRate smallRate * (W + (terminalRadius r W)^2))) := by
  refine (List.sum_le_length_nsmul _ (l.round.dim i ^ 2 *
    2^(entryRate smallRate * (W + (terminalRadius r W)^2))) ?_).trans ?_
  · intro x hx
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp hx
    exact (l.finish_visits i hr (Scan.branch request projection (l.enumerate i) g) K).1
  rw [smul_eq_mul,List.length_map]
  exact Nat.mul_le_mul_right _ (l.call_bound i hr K)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

