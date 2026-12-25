module

public import GIReduce.Bound.Height.Initial.Scale
public import Isomorphism.First.Quartic.Ordinary.Residual.Endpoint
public import Isomorphism.First.Quartic.First.Linear.Local
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Schedule

@[expose] public section

/-!
# Running the mathematical mixed schedule

The original frame root is a positive ticket, because its linear
test failed. The count theorem for the balanced mixed program is
applied only at this root. Its exponent is constant over all inputs.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM.Kernels

open GI.RAM GI.RAM.FrameTable.Promotion GI.Faithful GI.Faithful.Ordinary
open GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Quartic (Core Bounds ConfinedEquations Dispatch execution
  residual program_balanced)

set_option exponentiation.threshold 1024

variable {m d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {table q : Rules}
    (K : Kernels) (S : Core t hd k) (h : Bounds t e table q)
    (T : ConfinedEquations hd k q) (D : Dispatch S e table)

/-- Each physical job has its own wire. It is fixed before considering
the reply function. Only jobs actually reached on that function occur. -/
def Ready (m : ℕ) (E : Large.Linear.Domain) : Prop :=
  ∀ (j : Internal d) (F : Frame j) (he : F.Exact), E F → j.Compact →
    ∀ hh : F.Hard hd t.rules.aggregate,
      let hm := F.unfinished_mass hd hh.unfinished
      let L := D F he hm
      ∃ A : AuxWire L.X, ∀ f : Large.Linear.Answers F t.rules,
        (∀ z : F.Request t.rules, z.val.Good (f z)) →
        K.Handles A (Frame.Quartic.program S h T L) f he hm m

variable {E : Large.Linear.Domain}

theorem run (ok : K.Ready S h T D m E)
    (j : Internal d) (F : Frame j) (he : F.Exact) (entry : E F) (hc : j.Compact)
    (hh : F.Hard hd t.rules.aggregate) (f : Large.Linear.Answers F t.rules.aggregate)
    (hf : ∀ z : F.Request t.rules.aggregate, z.val.Good (f z)) :
    let q := (residual S h T D).expand j F he hh
    ∀ v out, Large.Linear.Visit f v out (Large.Replay.start F) q →
      ∀ s : State, Ports (6+m) s → s.reg 26 = Codec.nat.put d →
        RunsTo (turn m K.code) (s.set 0 v) (s.set 0 out)
          (turnCost m K.code (GI.Bound.HeightScale.visitExponent) K.factor K.power (2+d+q.localCost f+v.length)) := by
  intro q v out seen s hs hd'
  let hm := F.unfinished_mass hd hh.unfinished
  let L := D F he hm
  let P := execution S h T L he hm
  obtain ⟨A,handlers⟩ := ok j F he entry hc hh
  have active := K.execute A (Frame.Quartic.program S h T L) (inner f) he hm
    (handlers (inner f) (inner_good hf))
  have count := P.count (inner f) S.models S.estimates (program_balanced S h T L)
  exact replay P f K (A.wire F e t.rules) rfl (fun _ => rfl) rfl (GI.Bound.HeightScale.visitExponent) count
    active seen s hs hd'

end GI.Quartic.OrdinaryRAM.Kernels
