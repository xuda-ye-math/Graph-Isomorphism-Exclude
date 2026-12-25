module

public import GIReduce.Bound.Small.Cut

@[expose] public section

/-!
# Intersection services after the automatic cases

The new tests only enlarge work prices. The two dialogue interfaces
preserve the request bounds, the fallback threshold and the two
local order estimates. Each residual procedure is called with the
failure certificates of the tests preceding it.
-/

namespace GI.Faithful

structure Remaining (p : Parameters) (d : ℕ) where
  cut : LargeCut p d
  ordinary : LargeTop p d
  projection : Unlisted d p.index
  direct : LargeDirect d p.fallback

namespace Remaining

variable {p : Parameters} {d e : ℕ} (S : Remaining p d)

structure Correct : Prop where
  cut : S.cut.Correct
  ordinary : S.ordinary.Correct
  projection : S.projection.Correct
  direct : S.direct.Correct

structure Priced : Prop where
  cut : S.cut.Priced
  ordinary : S.ordinary.Priced
  projection : S.projection.Priced p.layers
  direct : S.direct.Priced p.direct

def extend (e : ℕ) : Services (p.withTests e) d where
  cut := S.cut.extend e
  ordinary := S.ordinary.extend e
  projection := S.projection.extend e
  direct := S.direct.extend e

theorem correct (h : S.Correct) : (S.extend e).Correct where
  cut := S.cut.correct h.cut
  ordinary := S.ordinary.correct h.ordinary
  projection := S.projection.correct h.projection
  direct := S.direct.correct h.direct

theorem priced (hd : 5 ≤ d) (h : S.Priced) : (S.extend e).Priced where
  cut := S.cut.priced hd h.cut
  ordinary := S.ordinary.priced h.ordinary
  projection := S.projection.priced h.projection
  direct := S.direct.priced hd h.direct

end Remaining

@[simp] theorem Parameters.withTests_domains (p : Parameters) (e : ℕ) :
    (p.withTests e).domains = p.domains := rfl

@[simp] theorem Parameters.withTests_fallback (p : Parameters) (e : ℕ) :
    (p.withTests e).fallback = p.fallback := rfl

end GI.Faithful
