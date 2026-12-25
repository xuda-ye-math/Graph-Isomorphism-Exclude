module

public import Isomorphism.First.Quartic.Projection.Unlisted
public import GIReduce.Bound.Cyclic.Ordinary

@[expose] public section

/-!
# Machine interfaces for the ordinary projection

The plain packet has no cyclic generators. Its first three tests
coincide with the general projection. Only the final branch accepts
the cap as an extra field and assumes that both searches failed.
-/

namespace GI.RAM.QuarticProjection

open GI.Faithful ShortRead.Second

structure OrdinaryProgram (k e : ℕ) {i : ℕ} (A : ∀ d, 5 ≤ d → OrdinaryProjection d i) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : SmallIndex i N t)
    (he : t.J.cyclicLifts = []) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    let z := (A d hd).solve e N t h he
    RunsTo code (s.set 0 (project N t)) (s.set 0 (answer t z.1)) (C * (N+2+d+z.2)^b)

structure OrdinaryResidual (k : ℕ) {i : ℕ} (A : ∀ d, 5 ≤ d → OrdinaryProjection d i) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : BeyondPowers i N t)
    (he : t.J.cyclicLifts = []) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    let z := (A d hd).run N t h he
    RunsTo code (s.set 0 (capped N t)) (s.set 0 (answer t z.1))
      (C * (projectedCap d N+2+d+z.2)^b)

end GI.RAM.QuarticProjection
