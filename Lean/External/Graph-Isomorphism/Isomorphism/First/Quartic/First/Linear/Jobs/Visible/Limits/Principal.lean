module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Packed

@[expose] public section

/-!
# The preliminary chart packs every returned coset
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

set_option maxHeartbeats 360000 in
theorem principal_action (L : First R t hd k) (b : L.Saved) (y : L.Chart)
    (hy : L.fits y) (h : L.reached (e := e) (.preliminary b y hy))
    (H : L.stages (GI.Faithful.Ordinary.Frame.Quartic.fullAttachments R t e) e)
    (scale : ChartRAM.Fits (ChartRAM.principalQuery L b y) ((N^v)^8)) :
    let z := atFirst L (.preliminary b y hy) h
    Small P f (output u v N) z (L.chart _ H b y hy h (P.recall (.inr z))) := by
  intro z
  apply priced
  exact last_bind (t := t) (u := u) (v := v) (L.presentation b) scale.degree
    (H b y hy h (P.recall (.inr z))).body f

end GI.Quartic.Large.Linear.Jobs.Visible.Limits
