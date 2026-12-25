module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.OrbitLink
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Stamp

@[expose] public section

/-!
# Exact orbit trace after projecting the computed site
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open GI.Bound GI.Abelian.Types
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

namespace Host

variable {d e k : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan} {hd : 5 ≤ d}
    (S : Core t hd k) (price : Mixed.Budget t e)
    (ha : 126 ≤ t.a) (allotted : Raised.Late.Available t (lateTable t) j)
    (P : Plan R t e hd k) (f : R.ShortAnswers t.rules)
    (good : ∀ q : R.Request t.rules, q.val.Good (f q))
    (z : Orbit.Job R t e hd k)

set_option maxHeartbeats 3000000 in
theorem orbit_trace (s : (orbitSite S price ha allotted P f good z).Schedule) :
    let u := orbitHandlers S price ha allotted P z
    Callback.visible (auxWire R t e hd k) P f (.inr (orbitNode z))
      (u.visits f) (u.body.requests f) s.script := by
  have h := s.visible
  dsimp only [Site.handlers,Site.start,Site.go,Site.x,orbitSite,orbitStage,orbitSetting,
    Setting.ofCut] at h
  dsimp only [orbitHandlers,Orbit.runStages,orbitGo]
  exact h

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
