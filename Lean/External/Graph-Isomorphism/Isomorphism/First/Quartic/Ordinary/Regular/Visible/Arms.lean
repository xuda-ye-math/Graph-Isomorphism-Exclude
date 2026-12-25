module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Visible.Packets
public import Isomorphism.First.Quartic.Ordinary.Regular.Arms

@[expose] public section

/-!
# Local obligations on visible ordinary frames

The upper program handles both copy counts and the same endpoint on
all actual paths. Rows use the enlarged packet. The elementary image
and its answer are unchanged.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Site

variable (a : Site) (m : ℕ) (c : Controller) (N : ℕ)

structure VisibleUpper : Prop where
  run : ∀ x : Exit.Target a,
    a.VisiblePerforms m c N .upper (visibleUpper a.j.measure x.G) x.branch

structure VisibleComparisons : Prop where
  first : ∀ w, Remaining.rows w ∈ a.path →
    a.VisiblePerforms m c N .early (VisibleRows.payload a.j.measure (a.y.frame.earlyStage a.y.exact) w)
      (a.early w)
  last : ∀ w, Remaining.direct (.layer (.rows w)) ∈ a.path →
    a.VisiblePerforms m c N .late (VisibleRows.payload a.j.measure (a.y.frame.lateStage a.y.exact) w)
      (a.rest.late w)
  copy : ∀ z w, Remaining.double z (.layer (.rows w)) ∈ a.path →
    a.VisiblePerforms m c N .late (VisibleRows.payload a.j.measure
      ((a.y.frame.originalFrame z).lateStage (a.y.frame.original_top a.y.exact z)) w)
      (a.rest.lateCopy z w)

structure VisibleEquations : Prop where
  direct : ∀ q, Remaining.direct (.affine q) ∈ a.path →
    a.VisiblePerforms m c N .active (Large.Linear.Jobs.affinePacket a.j.measure q)
      (a.primary.resolve a.rest.active q)
  copy : ∀ z q, Remaining.double z (.affine q) ∈ a.path →
    a.VisiblePerforms m c N .active (Large.Linear.Jobs.affinePacket a.j.measure q)
      ((a.secondary z).resolve (a.rest.activeCopy z) q)

structure VisibleCases : Prop where
  layers : a.VisibleLayers m visibleFormat c N
  upper : a.VisibleUpper m c N
  rows : a.VisibleComparisons m c N
  active : a.VisibleEquations m c N

end Site

end GI.Quartic.OrdinaryRAM.Regular

