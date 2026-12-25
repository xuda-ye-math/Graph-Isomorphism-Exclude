module

public import Isomorphism.SingleExponential.Projection.Walk.Packet

@[expose] public section
/-!
# Local program contracts for the inflation walk
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation

open GI.Faithful GI.Faithful.Layer ShortRead.Second
open GI.SingleExponential.Inflation (capacity chief leaves)

structure PlanProgram (k i : ℕ) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (_h : SmallIndex i N t)
    (_he : t.J.cyclicLifts = []) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (capped N t))
      (s.set 0 (plan (Inflated.Chain.build 0 (Slice.start t.J) le_rfl)))
      (C * (capacity d i N)^b)

structure EntryProgram (k i : ℕ) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (_h : SmallIndex i N t)
    (_he : t.J.cyclicLifts = []) (B : Slice t.J) (ht : B.group = ⊤) (s : State),
    s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (initial N t B)) (s.set 0 (Cyclic.pairs t (Inflated.entry t B ht).data))
      (C * (capacity d i N)^b)

structure VectorProgram (k i : ℕ) (A : ∀ d, Inflated.AffineSolver d i) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : SmallIndex i N t)
    (he : t.J.cyclicLifts = []) (B U : Slice t.J) (hb : t.J.cover.denominator ≤ B.group)
    (hu : B.group < U.group) (v : B.VectorLayer U)
    (z : t.AtSlice U) (_hz : ShortAt z) (s : State),
    s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (payload N t B U z))
      (s.set 0 (Cyclic.pairs t (Inflated.linear hu.le z
        (leaves t h he B U hb (v := v) (A d))).data))
      (C * (capacity d i N)^b)

structure ChiefProgram (main : GI.CFSG.Factors) (k i e : ℕ) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (_h : SmallIndex i N t)
    (_he : t.J.cyclicLifts = []) (B U : Slice t.J) (_hb : t.J.cover.denominator ≤ B.group)
    (_hu : B.group < U.group) (w : PerfectStep B U)
    (z : t.AtSlice U) (_hz : ShortAt z) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (payload N t B U z))
      (s.set 0 (Cyclic.pairs t (chief main hd N e w z).data)) (C * (capacity d i N)^b)

end GI.RAM.QuarticProjection.SingleExponential.Inflation
