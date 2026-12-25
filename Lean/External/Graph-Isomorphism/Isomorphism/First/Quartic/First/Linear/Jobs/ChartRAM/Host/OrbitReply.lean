module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.OrbitLink

@[expose] public section

/-!
# The visible answer of an orbit posting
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

private theorem wrapped (x : Site) :
    chartReply x.x.C (x.x.C.packed (x.handlers.body.run x.a.f)) = x.response := by
  rw [x.run]
  exact x.x.reply_eq _

set_option maxHeartbeats 1650000 in
theorem orbit_reply :
    let x := orbitSite S price ha allotted P f good z
    let u := orbitHandlers S price ha allotted P z
    chartReply z.data.presentation (z.data.presentation.packed (u.body.run f)) =
      x.response := by
  have h := wrapped (orbitSite S price ha allotted P f good z)
  dsimp only [Site.handlers,Site.start,Site.go,Site.x,orbitSite,orbitStage,orbitSetting,
    Setting.ofCut] at h
  dsimp only [orbitHandlers,Orbit.runStages,orbitGo,orbitSite,orbitStage,orbitSetting,
    Setting.ofCut]
  exact h

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
