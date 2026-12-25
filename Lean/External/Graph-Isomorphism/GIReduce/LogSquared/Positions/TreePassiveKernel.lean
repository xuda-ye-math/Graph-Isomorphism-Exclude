module

public import GIReduce.LogSquared.Positions.TreePassiveList

@[expose] public section

/-!
# Compute the kernel on all passive points without enumerating the label group
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.Service
variable {G X Y : Type} [Group G] [Fintype X] [DecidableEq X] [DecidableEq G]
    [Fintype Y] [DecidableEq Y] (D : Service.Domain G X) (ρ : RightAction G Y)
    (ys : List Y) (hy : ∀ y, y ∈ ys) (s : List G) (hs : listGroup s = ⊤)

def silent := D.reduce (D.ρ.kernelList ρ D.points ys s)

include hy hs in
theorem silent_eq : listGroup (silent D ρ ys s) = ρ.toPerm.ker := by
  rw [silent,D.reduce_eq,RightAction.kernelList_correct _ _ _ _ _ hy
    (D.ρ.sum_base_of_faithful _ _ _ D.covers D.faithful _),hs,top_inf_eq]

theorem silent_length : (silent D ρ ys s).length ≤ Fintype.card X^2 := D.reduce_bound _

end Passive

end Mixed
end GI.LogSquared.Positions
end

