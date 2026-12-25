module

public import GIReduce.LogSquared.Positions.TreeDualPanelResidual

@[expose] public section

/-!
# Solve a small active image on the current passive projection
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
variable {p r u W : ℕ} [Fact p.Prime] {O Z Y : Type} [Fintype O] {z : Limits}
    {B : O → PassiveFactor p r} {v : Instance p Y z}


variable [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (a : FrameData v Z B W u) (K : PanelKit p) (hr : 0 < r)

omit [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z] in
theorem FrameData.passive_bound (a : FrameData v Z B W u) :
    (∑ i, passiveWidth (B i)) ≤ W :=
  (Nat.le_add_right _ _).trans a.sum

variable [Fintype (Supported B)] (g : v.q.H)

def FrameData.lastJob :=
  (v.terminalInput v.envelope v.start g).along _
    (terminal_faithful a.passive hr a.passive_bound)

omit [Fintype Z] [DecidableEq Z] in
theorem FrameData.last_solvable :
    Group.IsSolvable (perm (a.lastJob hr g).incl).toPerm.range := by
  rw [perm,RightAction.toPerm_ofPerm]
  let x := v.terminalInput v.envelope v.start g
  exact (restrictPassive a.passive x.incl x.injective).solvable

def FrameData.last :=
  (terminalFamily B hr a.passive_bound).run (a.lastJob hr g) K (a.last_solvable hr g)

theorem FrameData.last_visits :
    squares (a.last K hr g).2 ≤ v.d^2 * 2^(entryRate smallRate * (W + (terminalRadius r W)^2)) := by
  have h := (terminalFamily B hr a.passive_bound).visits (a.lastJob hr g) K
    (a.last_solvable hr g)
  exact h.1.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      ((terminal_width B hr a.passive_bound).le.trans a.passive_bound) _))))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

