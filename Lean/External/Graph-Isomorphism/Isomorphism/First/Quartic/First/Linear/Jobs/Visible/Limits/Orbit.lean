module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Packed

@[expose] public section

/-!
# The orbit chart packs every returned coset
-/

noncomputable section

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible.Limits

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

open GI.Abelian.Preliminary (PairedController)
open GI.Abelian.Preliminary.Cover.Chart (pairedStageAction)

variable {j : Internal d} {R : Frame j} (P : Plan R t e hd k) (f : R.ShortAnswers t.rules)
    {u v : ℕ}

set_option maxHeartbeats 1650000 in
theorem orbit_action (y : Orbit.Job R t e hd k)
    (H : Orbit.stages (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) y)
    (scale : ChartRAM.Fits (ChartRAM.orbitQuery y) ((N^v)^8)) :
    let z : (extraJobs R t e hd k).Job := .inl (.inr y)
    Small P f (output u v N) z (Orbit.route _ y H (P.recall (.inr z))) := by
  intro z
  apply priced
  dsimp only [z,packetAt,orbit,chartPacket,Orbit.route,pairedStageAction,
    PairedController.action,Branch.Action.widen]
  exact last_bind (t := t) (u := u) (v := v) y.data.presentation scale.degree
    (H (P.recall (.inr z))).body f

end GI.Quartic.Large.Linear.Jobs.Visible.Limits
