module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Orbit

@[expose] public section

/-!
# Identifying the two descriptions of the orbit controller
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

abbrev orbitGo := P.recall (.inr (orbitNode z))

abbrev orbitHandlers := Orbit.runStages (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) S price ha allotted z
  (orbitGo P z)

include good in
set_option maxHeartbeats 1500000 in
theorem orbit_handlers :
    (orbitSite S price ha allotted P f good z).handlers =
      orbitHandlers S price ha allotted P z := by
  delta Site.handlers Site.start Site.go Site.x Matching.Stage.fragment orbitSite orbitStage
    orbitSetting Setting.ofCut orbitHandlers Orbit.runStages orbitGo
  dsimp only
  rfl

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
