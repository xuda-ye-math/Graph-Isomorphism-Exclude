module

public import GIReduce.Bound.SingleExponential.Ordinary.Execution
public import Isomorphism.First.Quartic.Ordinary.Residual.Assembly
public import Isomorphism.SingleExponential.Ordinary.Entry.Cost

@[expose] public section

/-!
# Running the unfinished ordinary frame

The unfinished test supplies positive mass for the initial ticket.
The chosen handlers compute the same mixed program as the semantic
continuation. Each reached node is replayed on the original wire,
with the original order of oracle calls.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame GI.Quartic.OrdinaryRAM GI.Quartic.Large
open GI.Faithful.Ordinary.Frame.Enumeration
open scoped GI.Quartic.OrdinaryRAM.Timing

variable {β : ℕ} [GI.Enumeration.Cells β]
    {machineTime : ℕ → ℕ} [timing : Timing machineTime]
    {d e k m : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} (U : Installation t e hd k)

abbrev installedResume : Continuation t.rules.aggregate d hd :=
  resume U.S U.h (Core.top U.S) (Core.dispatch U.S U.h U.active)

private theorem fee_le (hw : Timing.work d ≤ GI.SingleExponential.workScale d)
    (a : Invocation U) :
    a.credit ≤ 2+d+a.j.measure+(packet a.R).length+(reserve a.j)^64 := by
  have h₁ := (request_le_work_pow ((by decide : 2 ≤ 5).trans hd)).trans
    (Nat.pow_le_pow_left (work_le a.j) 64)
  have h₂ := (hw.trans (work_le a.j)).trans
    (Nat.le_self_pow (by decide : 64 ≠ 0) _)
  exact Nat.add_le_add (Nat.le_add_right _ _) (max_le h₁ h₂)

set_option maxHeartbeats 800000 in
theorem run_mixed (B : Devices) (P : Prepare m) (ok : B.Runs U m)
    (hw : Timing.work d ≤ GI.SingleExponential.workScale d)
    (j : Internal d) (F : Frame j) (he : F.Exact)
    (entry : Entry F) (compact : j.Compact) (hn : ¬ F.Reached hd)
    (f : GI.Quartic.Large.Linear.Answers F t.rules.aggregate)
    (hf : ∀ z : F.Request t.rules.aggregate, z.val.Good (f z))
    (v out : Bits) (seen : GI.Quartic.Large.Linear.Visit f v out
      (Replay.start F) (installedResume U j F he hn))
    (s : State) (hs : Ports (6+m) s) (hd' : s.reg 26 = Codec.nat.put d) :
    RunsTo (P.paidCode B.kernels) (s.set 0 v) (s.set 0 out)
      (P.coefficient B.kernels * (2+d+reserve j+v.length)^(65*P.exponent B.kernels)) := by
  let a : Invocation U := ⟨j,F,he,entry,compact,hn,inner f,inner_good hf⟩
  let E := execution U.S U.h (Core.top U.S) a.L he a.hm
  let A := GI.Quartic.Large.Linear.Jobs.auxWire F t e hd k
  have run := B.kernels.visible_at A a.P a.f a.he a.hm (B.visibleAt m ok a)
    ((by decide : 1 ≤ 2).trans (a.two le_rfl))
  exact replay_mixed B.kernels P E f (A.visible F e t.rules)
    rfl (fun _ => rfl) rfl hd he entry compact (a.count _ .root)
    a.credit (fee_le U hw a) run seen s hs hd'

end GI.SingleExponential.Frames
