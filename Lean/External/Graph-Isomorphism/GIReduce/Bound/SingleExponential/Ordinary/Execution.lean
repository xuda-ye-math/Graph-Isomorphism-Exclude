module

public import GIReduce.Bound.SingleExponential.Ordinary.Dialogue
public import GIReduce.Bound.Enumeration.Ordinary.Schedule

@[expose] public section

/-!
# Entering the balanced program directly after the kernel test

Failure to reach the top proves positive mass. This is all that the
initial mixed ticket needs. Neither the whole-group linear probe nor
the former size test on an intermediate quotient runs on this path.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration

variable {d k e : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {table q : Rules}
    (S : Core t hd k) (h : Bounds t e table q) (T : ConfinedEquations hd k q)
    (D : Dispatch S e table)

variable [method : GI.Vector.Affine.Job.Seed.Policy d]

def resume : Continuation t.rules.aggregate d hd :=
  fun _ F he hn =>
    let hm := F.unfinished_mass hd hn
    (execution S h T (D F he hm) he hm).expand

def execute : Ordinary.Exact.Solver (rules t.rules.aggregate) d :=
  solver (resume S h T D)

theorem execute_correct : (execute S h T D).Correct := by
  apply correct
  intro j F he hn f
  let hm := F.unfinished_mass hd hn
  let L := D F he hm
  exact (execution S h T L he hm).expand_correct f (program_correct S h T L)

theorem execute_priced :
    GI.SingleExponential.Exact.Priced (execute S h T D) := by
  apply priced
  intro j F he hn f
  let hm := F.unfinished_mass hd hn
  let L := D F he hm
  let A := execution S h T L he hm
  exact (expand_price A f S.models S.estimates
    (program_balanced S h T L) (program_priced S h T L)).2.1

theorem execute_charge {j : Internal d} (F : Frame j) (he : F.Exact)
    (f : ∀ z : F.Request (rules t.rules.aggregate), z.val.Reply) :
    ((execute S h T D).expand j F he).localCost f = reserve j :=
  charge (resume S h T D) F he f

end GI.SingleExponential.Frames
