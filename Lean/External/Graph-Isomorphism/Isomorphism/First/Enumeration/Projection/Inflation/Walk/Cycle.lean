module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Cycle
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Layer
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Schedule
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Select

@[expose] public section

/-!
# Execution of the reverse walk
-/

namespace GI.RAM.QuarticProjection.Inflation.Walk

open GI.Faithful GI.Faithful.Layer
open GI.Faithful.Inflated (Chain)
open GI.Enumeration.Inflation (capacity walk walk_length)

variable {main : GI.CFSG.Factors} {k i e r d N : ℕ} {A : ∀ d, Inflated.AffineSolver d i}
    {ha : ∀ d, (A d).Priced r} (L : Next k) (D : EnumerationStepProgram main (k+2) i e A ha)
    {t : TopQuestion d} (hd : 5 ≤ d) (h : BeyondPowers i N t) (he : t.J.cyclicLifts = [])
    {B : Slice t.J} (hb : t.J.cover.denominator ≤ B.group)
    (P : Chain (allowance d N) B) (s : State) (hs : s.reg 26 = Codec.nat.put d) (hc : Clean k s)

include hd hs hc

theorem enumerationConsume (target : State) (trail : Bits) (n : ℕ)
    (hl : (schedule P ++ trail).length ≤ (capacity d i N)^6)
    (after : RunsTo (enumerationCycle L D)
      (active k s (capped N t) trail (Cyclic.pairs t (walk main hd h.1.1.1 he (A d) (ha d) e hb P).data))
      target n) :
    RunsTo (enumerationCycle L D)
      (active k s (capped N t) (schedule P ++ trail) (launch t P)) target
      (n + P.levels * (1 + enumerationRowCost L D (capacity d i N))) := by
  induction P generalizing trail n with
  | done B ht =>
    rw [GI.Enumeration.Inflation.walk] at after
    exact after.mono (Nat.le_add_right _ _)
  | step B z m tail ih =>
    rw [schedule,List.append_assoc] at hl ⊢
    let next := walk main hd h.1.1.1 he (A d) (ha d) e (hb.trans z.strict.le) tail
    have hz : ShortAt next := fun _ hx =>
      walk_length main hd h.1.1.1 he (A d) (ha d) e (hb.trans z.strict.le) tail hx
    have hr : (Driver.frame (row B z.upper m) ++ trail).length ≤ (capacity d i N)^6 := by
      rw [List.length_append] at hl
      exact (Nat.le_add_left _ _).trans hl
    have step := oneRow_run_enumeration L D hd h he hb z.strict m next hz s hs hc trail hr
    rw [GI.Enumeration.Inflation.walk] at after
    have loop := RunsTo.loop_step (row_nonempty k s (capped N t) (row B z.upper m) trail
      (Cyclic.pairs t next.data)) step after
    have prev := ih (hb.trans z.strict.le) _ _ hl loop
    refine prev.mono ?_
    rw [Chain.levels,Nat.succ_mul]
    omega

theorem cycle_run_enumeration :
    RunsTo (enumerationCycle L D) (active k s (capped N t) (schedule P) (launch t P))
      (active k s (capped N t) [] (Cyclic.pairs t (walk main hd h.1.1.1 he (A d) (ha d) e hb P).data))
      (enumerationCycleCost L D (capacity d i N)) := by
  let ans := Cyclic.pairs t (walk main hd h.1.1.1 he (A d) (ha d) e hb P).data
  have hr : RunsTo (enumerationCycle L D) (active k s (capped N t) [] ans)
      (active k s (capped N t) [] ans) 1 :=
    Executes.within (.loop_stop (by simp [Test.eval,rows]))
  have h₀ := enumerationConsume L D hd h he hb P s hs hc _ [] 1
    (by rw [List.append_nil]; exact queue_bound_enumeration hd h P) hr
  rw [List.append_nil] at h₀
  exact h₀.mono (Nat.add_le_add_left (Nat.mul_le_mul_right _ (level_bound_enumeration hd h P)) _)

end GI.RAM.QuarticProjection.Inflation.Walk
