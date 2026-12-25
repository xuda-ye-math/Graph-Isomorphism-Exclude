module

public import GIReduce.LogSquared.Positions.TreePassiveRoundLeafTotal

@[expose] public section

/-!
# Small-section comparison with joint output, entry and solvable terminal bounds
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra Module FrameTree Discrepancy
variable {p r C : ℕ}

theorem seventh_exists (r : ℕ) : ∃ b : ℕ, r^7 ≤ b^4 :=
  ⟨r^7,Nat.le_self_pow (by decide) _⟩

/-- The ceiling of the seven-fourths power from the small-section hypothesis. -/
def sectionBits (r : ℕ) := Nat.find (seventh_exists r)

theorem sectionBits_le (r : ℕ) : sectionBits r ≤ (eighth r)^14 := by
  apply Nat.find_min'
  have h := Nat.pow_le_pow_left (eighth_spec r) 7
  rw [← pow_mul] at h
  rw [← pow_mul]
  exact h

theorem Small.at_eighth {G : Type} [Group G] (h : Small (sectionBits r) G) :
    Small ((eighth r)^14) G := by
  intro T _ _ _ hT
  exact (h T hT).trans (Nat.pow_le_pow_right (by decide) (sectionBits_le r))

open GI.FiniteAlgebra.Transport FrameTree.Levels GI.LogSquared.Models
variable [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y]
    {m : ℕ} {α : Type} (A : InitialFamily p r C)
    (x : Cyclic (ZMod p) (Full A.T Y) m α)
    (hs : Group.IsSolvable (perm x.incl).toPerm.range)

theorem InitialFamily.joint_count (main : CFSG) (c : CoverFacts) (f : PolarFacts)
    (M : Meets) (R : CoordinateWork p) :
    let K : PanelKit p := ⟨main,c,f,coordinateWork M R⟩
    let (y,l) := A.run x K hs
    let u := A.terminalList x K hs
    let entries := m^2 * 2^(entryRate C * (A.widthSum+r^2))
    let terminals := m^2 * 2^((terminalRate C + entryRate C) * (A.widthSum+r^2))
    answers y.result.answer = mixedSet x.task.action x.C x.x x.y ∧
    BudgetTest.Short y.result.answer ∧
    (∀ g, y.result.answer = some g → x.task.move g.rep y.unit x.x = x.y) ∧
    squares l ≤ entries ∧ l.length ≤ entries ∧
    u.length ≤ terminals ∧ (u.map leafBound).sum ≤ terminals * leafBound m := by
  intro K
  have h := A.result x K hs
  have hv := A.visits x K hs
  exact ⟨h.1,h.2.1,h.2.2,hv.1,hv.2,A.terminal_count x K hs,A.terminal_work x K hs⟩

end Passive

end Mixed
end GI.LogSquared.Positions
end

