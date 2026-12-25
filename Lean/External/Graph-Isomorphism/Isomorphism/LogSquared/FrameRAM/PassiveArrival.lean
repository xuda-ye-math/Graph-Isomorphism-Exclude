module

public import Isomorphism.LogSquared.FrameRAM.PassiveNext
public import GIReduce.LogSquared.Positions.TreeDualPanelIterate

@[expose] public section

/-! # Every query of the changed product has an inherited passive permutation layout -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

open DualAxis
namespace PassiveLayout
variable {p r s W w u d : ℕ} [Fact p.Prime] {Z V : Type} [Fintype Z]
    (l : Level p r w u Z V (levelLimit r w * d)) (hr : highThreshold ≤ r)
    (hs : s ≤ 2^r) (hW : W ≤ s*r) (hw : w ≤ W)
    [DecidableEq l.I] [∀ i, DecidableEq (l.T i)] [∀ o, Fintype (l.B o).G]
    (i : l.round.index)

abbrev destination (degree : ℕ) := profile l.pieces DualAxis.threshold
  (l.slots_bound hr hs hW hw i) (l.round.task i) l.data degree

theorem arrival (degree : ℕ) :
    (destination l hr hs hW hw i degree).Located r W u :=
  located l.pieces DualAxis.threshold (l.slots_bound hr hs hW hw i)
    (l.round.task i) l.data ((l.valid i).2.2.1.trans hw) (l.valid i).2.2.2.1 degree

end PassiveLayout

end GI.LogSquared.FrameRAM
end
