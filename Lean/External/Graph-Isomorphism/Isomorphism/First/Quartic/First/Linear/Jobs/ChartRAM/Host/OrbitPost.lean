module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.OrbitFlat
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.OrbitReply

@[expose] public section

/-!
# Combining the orbit callback events with the visible answer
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

theorem orbit_query : (orbitSite S price ha allotted P f good z).x.X = orbitQuery z := by
  dsimp only [Site.x,Setting.X,orbitSite,orbitStage,orbitSetting,Setting.ofCut,orbitQuery]

variable {r : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction r d)
    (hr : t.rates = r) (ht : HEq S.tables (T d hd))
include hr ht good

set_option maxHeartbeats 1800000 in
theorem orbit_post :
    let u := orbitHandlers S price ha allotted P z
    Posted T hd (auxWire R t e hd k) P f (.inr (orbitNode z)) (orbitQuery z).word
      (chartReply z.data.presentation)
      (u.body.bind fun a => .done (z.data.presentation.packed a)) (u.visits f) := by
  let x := orbitSite S price ha allotted P f good z
  obtain ⟨s⟩ := x.scheduled
  apply Posted.finish (chartReply z.data.presentation) z.data.presentation.packed
  refine ⟨s.script,orbit_trace S price ha allotted P f good z s,x,s,⟨hr,ht⟩,?_⟩
  dsimp only
  erw [orbit_reply S price ha allotted P f good z,← orbit_query S price ha allotted P f good z]
  rfl

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
