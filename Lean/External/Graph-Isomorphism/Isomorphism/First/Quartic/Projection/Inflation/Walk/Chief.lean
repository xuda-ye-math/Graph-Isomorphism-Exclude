module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Interface
public import GIReduce.Bound.Quartic.Inflation.Chief

@[expose] public section

/-!
# Program contract for a perfect layer
-/

namespace GI.RAM.QuarticProjection.Inflation

open GI.Faithful GI.Faithful.Layer ShortRead.Second
open GI.Quartic.Inflation (capacity chief)

structure ChiefProgram (k i e : ℕ) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (_h : BeyondPowers i N t)
    (_he : t.J.cyclicLifts = []) (B U : Slice t.J) (_hb : t.J.cover.denominator ≤ B.group)
    (_hu : B.group < U.group) (w : PerfectStep B U) (_hl : allowance d N < B.width U)
    (z : t.AtSlice U) (_hz : ShortAt z) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (payload N t B U z))
      (s.set 0 (Cyclic.pairs t (chief e w z).data)) (C * (capacity d i N)^b)

end GI.RAM.QuarticProjection.Inflation
