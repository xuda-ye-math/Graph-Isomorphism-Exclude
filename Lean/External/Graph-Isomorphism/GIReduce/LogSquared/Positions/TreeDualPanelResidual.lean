module

public import GIReduce.LogSquared.Positions.TreeDualPanelTurn

@[expose] public section

/-!
# Apply the level to the selected residual subgroup with its computed generators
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


open GI.LogSquared.Models
variable (a : FrameData v Z B W u)

variable (g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t) (s : Seeds g.sub.group)

def FrameData.residual : FrameData (v.residualInput g s) Z B W u where
  atlas := a.atlas
  passive := restrictPassive a.passive _ (inclusion_injective (v.residual_image g))
  sum := a.sum
  score := a.score

variable [Fintype Y] [DecidableEq Y] [Fintype Z] (K : PanelKit p)
    (hr : highThreshold ≤ r) (ht : 64 * Named.orderRate ≤ z.t)
    (D : Setup v) (routine : D.Routines v)
    (he : g.sub.group = D.selected v g.c)

def FrameData.change :
    Level p r a.width (u / 2) Z (reply (named v.P.L v.q.incl) (perm v.q.incl)
      v.q.task v.q.x v.q.y z.t g) (levelLimit r a.width * v.d) :=
  Classical.choice ((a.residual g (D.forTask v routine g he)).turn K.main K.covers hr ht
    (v.residual_gap g))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

