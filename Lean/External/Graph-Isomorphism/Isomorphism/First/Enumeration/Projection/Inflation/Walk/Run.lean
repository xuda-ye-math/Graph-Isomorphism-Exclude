module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Run
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Bounds
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Cycle
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Interface
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Layer
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Select
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Setup

@[expose] public section

/-!
# The complete layered computation on the original capped word
-/

namespace GI.RAM.QuarticProjection.Inflation.Walk

open GI.Faithful GI.Faithful.Layer GI.Tables Formula ShortRead.Second
open GI.Enumeration.Inflation (capacity enough outcome)

variable {main : GI.CFSG.Factors} {k i e r d N : ℕ} {A : ∀ d, Inflated.AffineSolver d i}
    {ha : ∀ d, (A d).Priced r} (P : EnumerationPlanProgram (k+1) i) (K : Open k) (E : EnumerationEntryProgram (k+2) i)
    (L : Next k) (D : EnumerationStepProgram main (k+2) i e A ha) (F : Closing k)

def enumerationCode : Program := .seq (enumerationSetup P K E) (.seq (enumerationCycle L D) F.code)

def enumerationCost (n : ℕ) := 1 + enumerationStartCost P K E n + (1 + enumerationCycleCost L D n + F.cost (n^10))

theorem enumerationPolynomial : Poly (enumerationCost P K E L D F) :=
  ((Poly.const 1).add (enumerationStartPoly P K E)).add (((Poly.const 1).add (enumerationCyclePoly L D)).add
    (F.poly.comp (pow_poly 10)))

theorem enumerationRun (hd : 5 ≤ d) (t : TopQuestion d) (h : BeyondPowers i N t)
    (he : t.J.cyclicLifts = []) (s : State) (hs : s.reg 26 = Codec.nat.put d)
    (hc : Clean k s) :
    RunsTo (enumerationCode P K E L D F) (s.set 0 (capped N t))
      (s.set 0 (answer t (t.finishPairs (outcome main hd h.1.1.1 he (A d) (ha d) e).data)))
      (enumerationCost P K E L D F (capacity d i N)) := by
  let z := outcome main hd h.1.1.1 he (A d) (ha d) e
  have h₂ : 2 ≤ capacity d i N :=
    (by decide : 2 ≤ 16).trans (enough i (t.min_measure.trans h.1.1.1.1))
  have h₀ := setup_run_enumeration P K E hd h he s hs hc
  have h₁ := cycle_run_enumeration L D hd h he (B := Slice.start t.J) le_rfl (chain N t) s hs hc
  have hz : ShortAt z := fun _ hx =>
    GI.Enumeration.Inflation.walk_length main hd h.1.1.1 he (A d) (ha d) e
      (B := Slice.start t.J) le_rfl (chain N t) hx
  have h₂' := F.run N t z.data s ((capacity d i N)^10) hc
    (Size.up h₂ (capped_bound_enumeration hd h) (by decide)) (pair_bound_enumeration hd h _ z hz)
  exact h₀.seq (h₁.seq h₂')

theorem capacity_fee_enumeration (t : TopQuestion d) (i N e v : ℕ) (hN : 16 ≤ N) :
    capacity d i N ≤ GI.Enumeration.Inflation.fee t i N e v := by
  have hn : 0 < capacity d i N :=
    (by decide : 0 < 16).trans_le (enough i hN)
  have hp := Nat.pow_pos hn (n := 8)
  have hr : 0 < Bounded.reserve ((capacity d i N)^8) (((capacity d i N)^8)^3) := by
    unfold Bounded.reserve Bounded.scan
    positivity
  unfold GI.Enumeration.Inflation.fee SmallWork.full SmallWork.scan
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  apply le_trans _ (Nat.le_mul_of_pos_right _ (Nat.pow_pos hp))
  apply le_trans _ (Nat.le_mul_of_pos_right _ hr)
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 8))
  exact (Nat.le_self_pow (by decide) _).trans (Nat.le_self_pow (by decide) _)

end GI.RAM.QuarticProjection.Inflation.Walk
