module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Interface
public import GIReduce.Bound.Enumeration.Inflation.Projection
public import GIReduce.Bound.Enumeration.Inflation.Scale

@[expose] public section

/-!
# Local program contracts for the inflation walk
-/

namespace GI.RAM.QuarticProjection.Inflation

open GI.Faithful GI.Faithful.Layer ShortRead.Second
open GI.Enumeration.Inflation (capacity)

structure EnumerationPlanProgram (k i : ℕ) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (_h : BeyondPowers i N t)
    (_he : t.J.cyclicLifts = []) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (capped N t))
      (s.set 0 (plan (Inflated.Chain.build (allowance d N) (Slice.start t.J) le_rfl)))
      (C * (capacity d i N)^b)

structure EnumerationEntryProgram (k i : ℕ) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (_h : BeyondPowers i N t)
    (_he : t.J.cyclicLifts = []) (B : Slice t.J) (ht : B.group = ⊤) (s : State),
    s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (initial N t B)) (s.set 0 (Cyclic.pairs t (Inflated.entry t B ht).data))
      (C * (capacity d i N)^b)

structure EnumerationListedProgram (k i : ℕ) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (_h : BeyondPowers i N t)
    (_he : t.J.cyclicLifts = []) (B U : Slice t.J) (_hb : t.J.cover.denominator ≤ B.group)
    (hu : B.group < U.group) (_hw : B.width U ≤ allowance d N)
    (z : t.AtSlice U) (_hz : ShortAt z) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (payload N t B U z))
      (s.set 0 (Cyclic.pairs t (TopQuestion.AtSlice.step B hu.le z).data)) (C * (capacity d i N)^b)

structure EnumerationBasicLinearProgram (k i : ℕ) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (_h : BeyondPowers i N t)
    (_he : t.J.cyclicLifts = []) (B U : Slice t.J) (_hb : t.J.cover.denominator ≤ B.group)
    (hu : B.group < U.group) (hs : SolvableSection B.group U.group) (v : B.VectorLayer U)
    (z : t.AtSlice U) (_hz : ShortAt z) (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (payload N t B U z))
      (s.set 0 (Cyclic.pairs t (Inflated.linear hu.le z (t.leaves B U hs v)).data))
      (C * (capacity d i N)^b)

structure EnumerationVectorProgram (k i : ℕ) {r : ℕ} (A : ∀ d, Inflated.AffineSolver d i)
    (ha : ∀ d, (A d).Priced r) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : BeyondPowers i N t)
    (he : t.J.cyclicLifts = []) (B U : Slice t.J) (hb : t.J.cover.denominator ≤ B.group)
    (hu : B.group < U.group) (v : B.VectorLayer U) (_hs : B.NoSolvable U)
    (_hl : allowance d N < B.width U) (z : t.AtSlice U) (_hz : ShortAt z) (s : State),
    s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (payload N t B U z))
      (s.set 0 (Cyclic.pairs t (Inflated.linear hu.le z
        (Inflated.leaves t h.1.1.1 he B U hb (v := v) (A d) (ha d))).data))
      (C * (capacity d i N)^b)

end GI.RAM.QuarticProjection.Inflation
