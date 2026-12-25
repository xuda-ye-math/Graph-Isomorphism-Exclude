module

public import GIReduce.LogSquared.Positions.TreeDualTraceNode

@[expose] public section

/-!
# Account for all complementary calls while retaining their inherited state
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
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y]
    {z : Limits}

variable {E : Envelope Y} (main : CFSG) (S : Inputs p Y z E)

abbrev Prices (S : Inputs p Y z E) :=
  ∀ w h hp a, Charges w (S.setup w h hp a)

variable (price : Prices S)

def frameCost (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v) : ℕ :=
  if hp : 0 < v.d then
    let D := S.setup v h hp (s hp)
    (price v h hp (s hp)).node main (S.boundary v h hp (s hp))
      (fun j hd hr => frameRun main S (D.next v j) (D.inside v E h j hd)
        (S.descend v h hp (s hp) j hd hr))
      (fun j hd hr => frameCost (D.next v j) (D.inside v E h j hd)
        (S.descend v h hp (s hp) j hd hr))
  else 0
termination_by v.P.rank
decreasing_by exact hr

theorem frameCost_le {m : Meter} {C : ℕ}
    (hc : ∀ w h hp a, Within (price w h hp a) m C)
    (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v) :
    frameCost main S price v h s ≤ C * m.total (frameRun main S v h s).log.events := by
  induction v,h,s using frameRun.induct S with
  | case1 v h s hp D ih =>
    rw [frameCost.eq_1,frameRun.eq_1,dite_eq_left hp,dite_eq_left hp]
    exact node_bound _ _ _ _ _ hp (hc v h hp (s hp)) ih
  | case2 v h s hp =>
    rw [frameCost.eq_1,dite_eq_right hp]
    exact Nat.zero_le _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

