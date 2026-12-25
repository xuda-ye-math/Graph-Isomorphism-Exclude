module

public import Isomorphism.First.Quartic.Projection.Unlisted
public import GIReduce.Bound.Cyclic.Linear

@[expose] public section

/-!
# Costed execution of the cyclic power comparisons

The cyclic index test is performed by the caller. The cap is retained
at the front of the projection packet for all intermediate levels.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful ShortRead.Second

structure PowersProgram (k e : ℕ) where
  code : Program
  A : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : FitsPowers N t)
    (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    let z := t.runPowers e N h
    RunsTo code (s.set 0 (capped N t)) (s.set 0 (answer t z.1))
      (A * (projectedCap d N+2+d+z.2)^b)

end GI.RAM.QuarticProjection
