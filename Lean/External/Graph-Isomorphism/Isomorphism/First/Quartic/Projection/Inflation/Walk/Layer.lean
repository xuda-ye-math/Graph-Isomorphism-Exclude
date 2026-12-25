module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Setup
public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Select

@[expose] public section

/-!
# A single reverse transition

The loader and the selected local solver share no scratch data.
The local solver sees both denominator lists and a paired answer
but cannot consume an additional row from the queue.
-/

namespace GI.RAM.QuarticProjection.Inflation.Walk

open GI.Faithful GI.Faithful.Layer GI.Tables Formula
open GI.Quartic.Inflation (capacity enough)

variable {k i e r d N : ℕ} {A : ∀ d, Inflated.AffineSolver d i}
    {ha : ∀ d, (A d).Priced r} (L : Next k) (D : StepProgram (k+2) i e A ha)
    {t : TopQuestion d}

def oneRow : Program := .seq L.code D.code
def cycle : Program := .loop (.nonempty (queue k)) (oneRow L D)
def rowCost (n : ℕ) := 1 + L.cost (n^10) + D.cost n
def cycleCost (n : ℕ) := 1 + n * (1 + rowCost L D n)

theorem rowPoly : Poly (rowCost L D) :=
  ((Poly.const 1).add (L.poly.comp (pow_poly 10))).add D.poly

theorem cyclePoly : Poly (cycleCost L D) :=
  (Poly.const 1).add (Poly.input.mul ((Poly.const 1).add (rowPoly L D)))

theorem oneRow_run (hd : 5 ≤ d) (h : BeyondPowers i N t) (he : t.J.cyclicLifts = [])
    {B U : Slice t.J} (hb : t.J.cover.denominator ≤ B.group) (hu : B.group < U.group)
    (m : Inflated.Mode (allowance d N) B U) (z : t.AtSlice U) (hz : ShortAt z)
    (s : State) (hs : s.reg 26 = Codec.nat.put d) (hc : Clean k s)
    (tail : Bits) (hl : (Driver.frame (row B U m) ++ tail).length ≤ (capacity d i N)^6) :
    RunsTo (oneRow L D)
      (active k s (capped N t) (Driver.frame (row B U m) ++ tail) (Cyclic.pairs t z.data))
      (active k s (capped N t) tail (Cyclic.pairs t
        (GI.Quartic.Inflation.step h.1.1.1 he (A d) (ha d) e hb hu.le m z).data))
      (rowCost L D (capacity d i N)) := by
  let n := capacity d i N
  have h₂ : 2 ≤ n := (by decide : 2 ≤ 16).trans (enough i (t.min_measure.trans h.1.1.1.1))
  have start := L.run s (packet N t B U m z tail) (n^10) (base_mem hc)
    (Size.up h₂ (capped_bound hd h) (by decide)) (Size.up h₂ hl (by decide))
    (pair_bound hd h U z hz)
  have stop := D.run d hd N t h he B U hb hu m z hz
    ((held k s (capped N t)).set (queue k) tail) (keep_degree hs _ _) (protected_state hc _ _)
  exact start.seq stop

end GI.RAM.QuarticProjection.Inflation.Walk
