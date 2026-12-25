module

public import GIReduce.LogSquared.Positions.TreeDualImageStop
public import GIReduce.LogSquared.Positions.TreeDualPassiveOutput

@[expose] public section

/-!
# Run the small-section comparison on restrictions of the terminal kernel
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
variable {p r W u m d : ℕ} [Fact p.Prime] {Z α β : Type}
    (l : Level p r W u Z α m) (i : l.round.index)
    (hr : 0 < r)

theorem Level.passive_bound (i : l.round.index) :
    (∑ o, passiveWidth (l.B o)) ≤ W :=
  (Nat.le_add_right _ _).trans (l.valid i).2.2.1

variable [Fintype (Supported l.B)]
abbrev Level.finalFamily := terminalFamily l.B hr (l.passive_bound i)
variable (j : Cyclic (ZMod p) (l.stop i) d β)

def Level.finalJob : Cyclic (ZMod p) (Full (l.finalFamily i hr).T Z) d β :=
  j.along _ (terminal_faithful (l.stopped i) hr (l.passive_bound i))

theorem Level.final_solvable :
    Group.IsSolvable (perm (l.finalJob i hr j).incl).toPerm.range := by
  rw [perm,RightAction.toPerm_ofPerm]
  exact (restrictPassive (l.stopped i) j.incl j.injective).solvable

variable [Fintype Z] [DecidableEq Z] (K : PanelKit p)
def Level.finish := (l.finalFamily i hr).run (l.finalJob i hr j) K (l.final_solvable i hr j)

theorem Level.finish_visits :
    let cost := d^2 * 2^(entryRate smallRate * (W + (terminalRadius r W)^2))
    squares (l.finish i hr j K).2 ≤ cost ∧ (l.finish i hr j K).2.length ≤ cost := by
  intro cost
  have h := (l.finalFamily i hr).visits (l.finalJob i hr j) K (l.final_solvable i hr j)
  have hw : (l.finalFamily i hr).widthSum ≤ W :=
    (terminal_width l.B hr (l.passive_bound i)).le.trans (l.passive_bound i)
  have hc : d^2 * 2^(entryRate smallRate *
      ((l.finalFamily i hr).widthSum + (terminalRadius r W)^2)) ≤ cost :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide)
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right hw _)))
  exact ⟨h.1.trans hc,h.2.trans hc⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

