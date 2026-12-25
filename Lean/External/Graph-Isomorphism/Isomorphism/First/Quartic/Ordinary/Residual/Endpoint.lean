module

public import Isomorphism.First.Quartic.Ordinary.Residual.Kernels
public import Isomorphism.First.Quartic.Ordinary.Residual.Turn
public import GIReduce.Bound.Ordinary.Enlarge.Solver.Registered

@[expose] public section

/-!
# Replaying an aggregated ordinary execution

Aggregation changes a bound in the request type. It changes neither
the transmitted word, the answer, the cost nor the order of the list.
This allows the actual transcript to drive the mixed computation.
-/

noncomputable section

namespace GI.Quartic.OrdinaryRAM

open GI.RAM GI.RAM.FrameTable.Promotion
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame

universe u v

variable {d m : ℕ} {j : Internal d} {R : Frame j} {c : Rules}

def source (R : Frame j) : Source :=
  ⟨key R.owner,FrameTable.installedVector R,j.payload.encode⟩

def inner (f : Large.Linear.Answers R c.aggregate) : Large.Linear.Answers R c :=
  fun z => f (Execution.widen z)

theorem inner_good {f : Large.Linear.Answers R c.aggregate}
    (hf : ∀ z : R.Request c.aggregate, z.val.Good (f z)) :
    ∀ z : R.Request c, z.val.Good (inner f z) := fun z => hf (Execution.widen z)

variable (T : Execution.{u,v} R c) (f : Large.Linear.Answers R c.aggregate)

theorem localCost : T.expand.localCost f = (T.program.execute T.root).localCost (inner f) := by
  have h : T.expand.localCost f = T.run.localCost (inner f) :=
    Query.reindex_cost Execution.widen f T.run
  rw [h,Execution.run,Query.localCost_bind,Query.localCost,Nat.add_zero]

theorem observe {v out : Bits}
    (seen : Large.Linear.Visit f v out (Large.Replay.start R) T.expand) :
    Seen v out (false :: (source R).input)
      (((T.program.execute T.root).requests (inner f)).map (pair (inner f)))
      (j.encodeReply (cast T.result ((T.program.execute T.root).run (inner f)))) := by
  have h := visit seen
  have hq : T.expand.requests f = (T.run.requests (inner f)).map Execution.widen :=
    Query.reindex_requests Execution.widen f T.run
  have hr : T.expand.run f = T.run.run (inner f) := Query.reindex_run Execution.widen f T.run
  rw [hq, hr, Execution.run,
    Query.requests_bind, Query.requests, List.append_nil, List.map_map,
    Query.run_bind, Query.run] at h
  exact h

variable (K : Kernels)

theorem replay (W : Wire T.B (fun z : R.Request c => z.val.Reply))
    (hw : W.input T.root = initial R)
    (hy : ∀ a, W.output T.root a = j.encodeReply (cast T.result a))
    (hlog : W.pair (inner f) = pair (inner f))
    (e : ℕ) (hc : T.program.count (inner f) T.root ≤ j.measure ^ e)
    (run : W.Executes T.program (inner f) T.root m d K.code
      (K.factor * (2+d+j.measure+(packet R).length+
        (T.program.execute T.root).localCost (inner f)) ^ K.power))
    {v out : Bits} (seen : Large.Linear.Visit f v out (Large.Replay.start R) T.expand)
    (s : State) (hs : Ports (6+m) s) (hd : s.reg 26 = Codec.nat.put d) :
    RunsTo (turn m K.code) (s.set 0 v) (s.set 0 out)
      (turnCost m K.code e K.factor K.power (2+d+T.expand.localCost f+v.length)) := by
  rw [Wire.Executes, Wire.result, hw, hy, hlog, ← localCost T f] at run
  exact turn_run (source R) e K.factor K.power (T.expand.localCost f)
    run (Nat.mul_le_mul_right _ hc) (observe T f seen) s hs hd

end GI.Quartic.OrdinaryRAM
