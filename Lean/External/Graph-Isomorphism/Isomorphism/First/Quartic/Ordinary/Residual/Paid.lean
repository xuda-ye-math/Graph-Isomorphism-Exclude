module

public import GIReduce.Bound.Enumeration.Ordinary.Schedule
public import GIReduce.Bound.Enumeration.Ordinary.Controller
public import GITheory.Bound.Enumeration.Scale
public import GIReduce.Bound.Height.Initial.Scale
public import Isomorphism.First.Quartic.Ordinary.Residual.PaidTurn

@[expose] public section

/-!
# A prepaid hard expansion on the ordinary RAM

Only the root charge is new. The ordered questions and replies, the
choice of branches and the exact recursive results all come from
the unmodified mixed execution. No charge is inserted at a child.
-/

open scoped GI.Vector.Affine.Job.Seed.DirectTables

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration (Core Bounds ConfinedEquations Dispatch execution
  program_balanced)

set_option exponentiation.threshold 1024

universe u v

variable {m d : ℕ} (K : Kernels) (P : Prepare m)

theorem Prepare.observed {j : Internal d} {R : Frame j} {c : Rules}
    (T : Execution.{u,v} R c) (f : Large.Linear.Answers R c.aggregate)
    (W : Wire T.B (fun z : R.Request c => z.val.Reply))
    (hw : W.input T.root = initialVisible R)
    (hy : ∀ a, W.output T.root a = j.encodeReply (cast T.result a))
    (hlog : W.pair (inner f) = pair (inner f))
    (hd : 5 ≤ d) (he : R.Exact) (entry : Large.Entry R) (compact : j.Compact)
    (hc : T.program.count (inner f) T.root ≤ j.measure ^ (GI.Bound.HeightScale.visitExponent))
    (run : W.Executes T.program (inner f) T.root m d K.code
      (K.factor * (2+d+j.measure+(packet R).length+
        (T.program.execute T.root).localCost (inner f)+GI.Enumeration.workScale d)^K.power))
    {v out : Bits} (seen : Large.Linear.Visit f v out (Large.Replay.start R)
      (.charge (GI.Enumeration.workScale d) T.expand))
    (s : State) (hs : Ports (6+m) s) (hd' : s.reg 26 = Codec.nat.put d) :
    RunsTo (P.paidCode K) (s.set 0 v) (s.set 0 out)
      (P.coefficient K * (2+d+(GI.Enumeration.workScale d+T.expand.localCost f)+v.length)^P.exponent K) := by
  rw [Wire.Executes,Wire.result,hw,hy,hlog,← localCost T f,
    Nat.add_assoc _ (T.expand.localCost f) (GI.Enumeration.workScale d),
    Nat.add_comm (T.expand.localCost f) (GI.Enumeration.workScale d)] at run
  rw [Large.Linear.Visit] at seen
  exact P.replay K hd R he entry compact (GI.Enumeration.workScale d+T.expand.localCost f)
    run (Nat.mul_le_mul_right _ hc) (observe T f seen) s hs hd'

namespace Kernels

variable {e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {table q : Rules}
    (S : Core t hd k) (h : Bounds t e table q)
    (T : ConfinedEquations hd k q) (D : Dispatch S e table)

def ReadyVisible (m : ℕ) : Prop :=
  ∀ (j : Internal d) (F : Frame j) (he : F.Exact), Large.Entry F → j.Compact →
    ∀ hh : F.Hard hd t.rules.aggregate,
      let hm := F.unfinished_mass hd hh.unfinished
      let L := D F he hm
      ∃ A : AuxWire L.X, ∀ f : Large.Linear.Answers F t.rules,
        (∀ z : F.Request t.rules, z.val.Good (f z)) →
        K.Visible A (Frame.Enumeration.program S h T L) f he hm m

theorem paid_run (ok : K.ReadyVisible S h T D m)
    (j : Internal d) (F : Frame j) (he : F.Exact) (entry : Large.Entry F) (hc : j.Compact)
    (hh : F.Hard hd t.rules.aggregate) (f : Large.Linear.Answers F t.rules.aggregate)
    (hf : ∀ z : F.Request t.rules.aggregate, z.val.Good (f z)) :
    let p := (Frame.Enumeration.residual S h T D).expand j F he hh
    ∀ v out, Large.Linear.Visit f v out (Large.Replay.start F) (.charge (GI.Enumeration.workScale d) p) →
      ∀ s : State, Ports (6+m) s → s.reg 26 = Codec.nat.put d →
        RunsTo (P.paidCode K) (s.set 0 v) (s.set 0 out)
          (P.coefficient K * (2+d+(GI.Enumeration.workScale d+p.localCost f)+v.length)^P.exponent K) := by
  intro p v out seen s hs hd'
  let hm := F.unfinished_mass hd hh.unfinished
  let L := D F he hm
  let E := execution S h T L he hm
  obtain ⟨A,handlers⟩ := ok j F he entry hc hh
  have active := K.visible_execute A (Frame.Enumeration.program S h T L) (inner f) he hm
    (handlers (inner f) (inner_good hf))
  have count := E.count (inner f) S.models S.estimates (program_balanced S h T L)
  exact P.observed K E f (A.visible F e t.rules) rfl (fun _ => rfl) rfl
    hd he entry hc count active seen s hs hd'

end Kernels

end GI.Quartic.OrdinaryRAM
