module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Prepare
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Profile

@[expose] public section

/-!
# The actual chart profiles

The number of kernel roots is the product of the row count and the
number of stored kernel generators. The principal denominator comes
from an arbitrary saved reply, whereas the orbit chart is faithful.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}

theorem principal_profile (L : First R t hd k) (b : L.Saved) (y : L.Chart) (hy : L.fits y) :
    Profile (principalQuery L b y)
      (L.task.linearCounts L.frame L.equation.source.inside L.equation.live) := by
  let q := L.task
  let F := L.frame
  let hu := L.equation.source.inside
  let ha := L.equation.live
  have bds := q.principal_direct_lengths F hu ha L.exact b
  exact ⟨rfl,rfl,rfl,rfl,q.principal_generators_length F hu ha,
    bds.1,bds.2,hy.1,hy.2⟩

set_option maxHeartbeats 1500000 in
theorem orbit_profile (z : Orbit.Job R t e hd k) :
    Profile (orbitQuery z) (z.data.task.orbitCounts z.data.frame z.data.seed) := by
  let q := z.data.task
  let F := z.data.frame
  let w := z.data.seed
  have lists := q.orbitCount_lists F w z.data.request
    ((q.orbitFits_iff F w _).mp z.data.bounded)
  refine ⟨rfl,rfl,rfl,List.length_finRange,q.orbitChartInput_length F w z.data.live z.data.exact,
    q.orbitRoots_length F w,Nat.zero_le _,?_,?_⟩
  · exact lists.1
  · exact lists.2

end GI.Quartic.Large.Linear.Jobs.ChartRAM
