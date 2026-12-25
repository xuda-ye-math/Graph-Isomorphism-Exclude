module

public import GIReduce.LogSquared.Positions.TreePassiveRoundOrigin

@[expose] public section

/-!
# Joint output and aggregate dimension bound for faithful input families
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra Module FrameTree Discrepancy
variable {p r C : ℕ}

open GI.FiniteAlgebra.Transport FrameTree.Levels
variable [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y]
    {m : ℕ} {α : Type} (A : InitialFamily p r C)
    (x : Cyclic (ZMod p) (Full A.T Y) m α)

def InitialFamily.instanceOf : Instance p Y A.limits := ⟨A.panel,m,α,x⟩

omit [Fintype Y] [DecidableEq Y] in
theorem InitialFamily.tuned : (A.instanceOf x).Tuned :=
  (A.instanceOf x).tuned_of_cut A.positive rfl

variable (K : PanelKit p)
    (hs : Group.IsSolvable (perm x.incl).toPerm.range)

def InitialFamily.run :=
  monitored K (A.instanceOf x) A.prime A.small (A.tuned x) rfl hs

theorem InitialFamily.result :
    let c := (A.run x K hs).1
    answers c.result.answer = mixedSet x.task.action x.C x.x x.y ∧
    BudgetTest.Short c.result.answer ∧
    (∀ g, c.result.answer = some g → x.task.move g.rep c.unit x.x = x.y) := by
  intro c
  exact ⟨c.result.sound,c.result.short,c.correct⟩

theorem InitialFamily.visits :
    let l := (A.run x K hs).2
    let cost := m^2 * 2^(entryRate C * (A.widthSum + r^2))
    squares l ≤ cost ∧ l.length ≤ cost :=
  monitored_cost K (A.instanceOf x) A.prime A.small (A.tuned x) rfl hs A.initial

end Passive

end Mixed
end GI.LogSquared.Positions
end

