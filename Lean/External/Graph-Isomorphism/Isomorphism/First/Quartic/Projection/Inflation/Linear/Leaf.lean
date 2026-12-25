module

public import Isomorphism.First.Quartic.Projection.Inflation.Walk.Interface

@[expose] public section

/-!
# Singleton calls in the elementary equalizer

The request carries the immutable projection input and both endpoint
slices. The varying part consists of a position and a paired coset on
the original permutation domain. The returned word precedes the
shortening that closes each comparison.
-/

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Faithful GI.Faithful.Layer ShortRead
open GI.Quartic.Inflation (capacity)

def request {d : ℕ} (N : ℕ) (t : TopQuestion d) (B U : Slice t.J)
    (j : Fin t.q) (a : GeneratorCoset (t.Source × t.Source)) :=
  Driver.frame (capped N t) ++ (Driver.frame (slice B) ++
    (Driver.frame (slice U) ++ (Codec.nat.put j.val ++ Pullback.coset (Wreath.square t.faithful) a)))

structure SolvableLeaf (k i : ℕ) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (_h : BeyondPowers i N t)
    (_he : t.J.cyclicLifts = []) (B U : Slice t.J) (_hb : t.J.cover.denominator ≤ B.group)
    (hs : SolvableSection B.group U.group) (v : B.VectorLayer U)
    (j : Fin t.q) (a : GeneratorCoset (t.Source × t.Source))
    (e : Site (t.quotient B) (B.passage U v.strict.le) j a)
    (hl : 2^a.generators.length ≤ Nat.card (t.Source × t.Source))
    (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (request N t B U j a))
      (s.set 0 (Pullback.reply (Wreath.square t.faithful)
        (t.leaves B U hs v j a e hl).data.answer))
      (C * (capacity d i N)^b)

structure VectorLeaf (k i : ℕ) {r : ℕ} (A : ∀ d, Inflated.AffineSolver d i)
    (ha : ∀ d, (A d).Priced r) where
  code : Program
  C : ℕ
  b : ℕ
  run : ∀ d (_hd : 5 ≤ d) (N : ℕ) (t : TopQuestion d) (h : BeyondPowers i N t)
    (he : t.J.cyclicLifts = []) (B U : Slice t.J) (hb : t.J.cover.denominator ≤ B.group)
    (v : B.VectorLayer U) (_hs : B.NoSolvable U) (_hw : allowance d N < B.width U)
    (j : Fin t.q) (a : GeneratorCoset (t.Source × t.Source))
    (e : Site (t.quotient B) (B.passage U v.strict.le) j a)
    (hl : 2^a.generators.length ≤ Nat.card (t.Source × t.Source))
    (s : State), s.reg 26 = Codec.nat.put d → Clean k s →
    RunsTo code (s.set 0 (request N t B U j a))
      (s.set 0 (Pullback.reply (Wreath.square t.faithful)
        (Inflated.leaves t h.1.1.1 he B U hb (v := v) (A d) (ha d) j a e hl).data.answer))
      (C * (capacity d i N)^b)

end GI.RAM.QuarticProjection.Inflation.Linear
