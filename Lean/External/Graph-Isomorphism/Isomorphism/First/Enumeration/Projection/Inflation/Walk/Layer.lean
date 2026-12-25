module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Layer
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Bounds
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Select

@[expose] public section

/-!
# A single reverse transition
-/

namespace GI.RAM.QuarticProjection.Inflation.Walk

open GI.Faithful GI.Faithful.Layer GI.Tables Formula
open GI.Enumeration.Inflation (capacity enough)

variable {main : GI.CFSG.Factors} {k i e r d N : ℕ} {A : ∀ d, Inflated.AffineSolver d i}
    {ha : ∀ d, (A d).Priced r} (L : Next k) (D : EnumerationStepProgram main (k+2) i e A ha)
    {t : TopQuestion d}

def enumerationOneRow : Program := .seq L.code D.code
def enumerationCycle : Program := .loop (.nonempty (queue k)) (enumerationOneRow L D)
def enumerationRowCost (n : ℕ) := 1 + L.cost (n^10) + D.cost n
def enumerationCycleCost (n : ℕ) := 1 + n * (1 + enumerationRowCost L D n)

theorem enumerationRowPoly : Poly (enumerationRowCost L D) :=
  ((Poly.const 1).add (L.poly.comp (pow_poly 10))).add D.poly

theorem enumerationCyclePoly : Poly (enumerationCycleCost L D) :=
  (Poly.const 1).add (Poly.input.mul ((Poly.const 1).add (enumerationRowPoly L D)))

theorem oneRow_run_enumeration (hd : 5 ≤ d) (h : BeyondPowers i N t) (he : t.J.cyclicLifts = [])
    {B U : Slice t.J} (hb : t.J.cover.denominator ≤ B.group) (hu : B.group < U.group)
    (m : Inflated.Mode (allowance d N) B U) (z : t.AtSlice U) (hz : ShortAt z)
    (s : State) (hs : s.reg 26 = Codec.nat.put d) (hc : Clean k s)
    (tail : Bits) (hl : (Driver.frame (row B U m) ++ tail).length ≤ (capacity d i N)^6) :
    RunsTo (enumerationOneRow L D)
      (active k s (capped N t) (Driver.frame (row B U m) ++ tail) (Cyclic.pairs t z.data))
      (active k s (capped N t) tail (Cyclic.pairs t
        (GI.Enumeration.Inflation.step main hd h.1.1.1 he (A d) (ha d) e hb hu.le m z).data))
      (enumerationRowCost L D (capacity d i N)) := by
  let n := capacity d i N
  have h₂ : 2 ≤ n := (by decide : 2 ≤ 16).trans (enough i (t.min_measure.trans h.1.1.1.1))
  have start := L.run s (packet N t B U m z tail) (n^10) (base_mem hc)
    (Size.up h₂ (capped_bound_enumeration hd h) (by decide)) (Size.up h₂ hl (by decide))
    (pair_bound_enumeration hd h U z hz)
  have stop := D.run d hd N t h he B U hb hu m z hz
    ((held k s (capped N t)).set (queue k) tail) (keep_degree hs _ _) (protected_state hc _ _)
  exact start.seq stop

end GI.RAM.QuarticProjection.Inflation.Walk
