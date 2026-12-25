module

public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import Isomorphism.First.Quartic.Ordinary.Regular.Packets
public import Isomorphism.First.Quartic.Ordinary.Regular.Route

@[expose] public section

/-!
# The nine structural cases of the ordinary handler

The direct and copied cases use one controller. The upper targets
retain the original path, the row arms use the early or late source
on that path, and the elementary calls resolve the actual branch of
the raised top service. Obligations are restricted to visited jobs.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular

open GI.RAM GI.Tasks GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Graph.FirstPlans.Alternative.Candidate.Source (Eval)

namespace Site

variable (a : Site)

def early (w : GeneratorCoset (a.y.job.cover.group × a.y.job.cover.group)) :=
  let K := a.S.kit a.j
  let h := a.S.scope a.h.paths a.y
  let P := Raised.focused (a.y.frame.earlyStage a.y.exact) w K.order h K.grant.toBudget
    K.tables K.correct K.priced a.hd
  Raised.early a.go h K.grant (a.S.ports a.h.paths a.y a.L.X) w K.order P K.models

variable (m : ℕ) (c : Controller) (N : ℕ)

structure Upper : Prop where
  run : ∀ (x : Exit.Target a), x.branch.body.localCost a.f ≤ a.cost →
    a.Performs m c N .upper x.word x.branch

structure Comparisons : Prop where
  first : ∀ w, Remaining.rows w ∈ a.path →
    a.Performs m c N .early (Rows.payload a.j.measure (a.y.frame.earlyStage a.y.exact) w)
      (a.early w)
  last : ∀ w, Remaining.direct (.layer (.rows w)) ∈ a.path →
    a.Performs m c N .late (Rows.payload a.j.measure (a.y.frame.lateStage a.y.exact) w)
      (a.rest.late w)
  copy : ∀ z w, Remaining.double z (.layer (.rows w)) ∈ a.path →
    a.Performs m c N .late (Rows.payload a.j.measure
      ((a.y.frame.originalFrame z).lateStage (a.y.frame.original_top a.y.exact z)) w)
      (a.rest.lateCopy z w)

structure Equations : Prop where
  direct : ∀ q, Remaining.direct (.affine q) ∈ a.path →
    a.Performs m c N .active (Large.Linear.Jobs.affinePacket a.j.measure q)
      (a.primary.resolve a.rest.active q)
  copy : ∀ z q, Remaining.double z (.affine q) ∈ a.path →
    a.Performs m c N .active (Large.Linear.Jobs.affinePacket a.j.measure q)
      ((a.secondary z).resolve (a.rest.activeCopy z) q)

structure Cases : Prop where
  layers : a.Layers m format c N
  upper : a.Upper m c N
  rows : a.Comparisons m c N
  active : a.Equations m c N

theorem upper_of_prepared (r : Exit.Engine) (hN : 1 ≤ N) (h : c.arm .upper = r.routine m)
    (prep : ∀ x : Exit.Target a, x.branch.body.localCost a.f ≤ a.cost → x.Prepared r m N) :
    a.Upper m c N :=
  ⟨fun x hcost => x.performs r hN (prep x hcost) c h⟩

end Site

end GI.Quartic.OrdinaryRAM.Regular

