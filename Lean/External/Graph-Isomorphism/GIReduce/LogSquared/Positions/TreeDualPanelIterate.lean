module

public import GIReduce.LogSquared.Positions.TreeDualPanelRun

@[expose] public section

/-!
# Run the level recursion, halving the square allowance once per change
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
open Function Module GI.LogSquared.Models
variable {p r s W t : ℕ} [Fact p.Prime] {Z : Type} [Fintype Z] [DecidableEq Z]
    (K : PanelKit p) (hr : highThreshold ≤ r) (ht : 64 * Named.orderRate ≤ t)
    (hs : s ≤ 2^r) (hW : W ≤ s*r)

variable {w u d : ℕ} {α : Type} (hw : w ≤ W)
    (l : Level p r w u Z α (levelLimit r w * d))

omit [Fintype Z] [DecidableEq Z] in
include hr hs hW hw in
theorem Level.slots_bound (i : l.round.index) : Fintype.card l.I + 1 ≤ 2^(32*r) :=
  panel_count l.pieces (large_positive hr) hs hW
    ((Nat.le_add_left _ _).trans ((l.valid i).2.2.1.trans hw))

def advance (go : Down p r W (u / 2) Z) (i : l.round.index) : l.round.answer i := by
  classical
  let _ : ∀ o, Fintype (l.B o).G := fun _ => Fintype.ofFinite _
  let D := passiveDomain l.data
  let _ : Fintype (Supported l.B) := Fintype.ofFinite _
  exact readFrame l.pieces t (l.slots_bound hr hs hW hw i) D.ρ.toPerm D.faithful
    (l.round.task i) l.data ((l.valid i).2.2.1.trans hw) (l.valid i).2.2.2.1 K hr ht go

def iterateLevels : ∀ (_ u : ℕ), Down p r W u Z
  | 0, _ => by
    classical
    intro _ _ l
    let _ : Fintype (Supported l.B) := Fintype.ofFinite _
    exact l.resolve (large_positive hr) K
  | k+1, u => by
    intro hw _ l
    exact l.round.program.run (advance K hr ht hs hW hw l (iterateLevels k (u / 2)))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

