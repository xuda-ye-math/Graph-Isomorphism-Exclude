module

public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.Stamp
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Host.OrbitPost

@[expose] public section

/-!
# Posting the orbit action on its actual auxiliary wire

The final map of the orbit controller compresses the result on the
original chart. The visible script is the one for the uncompressed
controller body.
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

variable {r : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction r d)
    (hr : t.rates = r) (ht : HEq S.tables (T d hd))
set_option maxHeartbeats 1400000 in
theorem orbit_ticket (H : Orbit.stages (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) z)
    (h : let u := H (P.recall (.inr (orbitNode z)))
         Posted T hd (auxWire R t e hd k) P f (.inr (orbitNode z)) (orbitQuery z).word
           (chartReply z.data.presentation) (u.body.bind fun a => .done (z.data.presentation.packed a))
           (u.visits f)) :
    GI.Quartic.Large.Linear.Jobs.Visible.Displays P f (orbitNode z)
      (Orbit.route (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) z H (P.recall (.inr (orbitNode z))))
      (Supports T) := by
  apply display
  unfold orbitNode
  rw [orbit_word]
  dsimp only [orbitNode] at h
  dsimp only [packetAt,orbit,chartPacket,Orbit.route,Cover.Chart.pairedStageAction,
    PairedController.action, Branch.Action.widen]
  exact h

include hr ht good

set_option maxHeartbeats 1150000 in
theorem orbit_display :
    GI.Quartic.Large.Linear.Jobs.Visible.Displays P f (orbitNode z)
      (Orbit.route (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) z (Orbit.runStages (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) S price ha allotted z)
        (P.recall (.inr (orbitNode z)))) (Supports T) := by
  exact orbit_ticket P f z T (Orbit.runStages (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) S price ha allotted z)
    (orbit_post S price ha allotted P f good z T hr ht)

end Host
end GI.Quartic.Large.Linear.Jobs.ChartRAM
