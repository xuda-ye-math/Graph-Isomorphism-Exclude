module

public import GIReduce.Bound.Cyclic.Wide
public import GIReduce.Bound.Small.Services

@[expose] public section

/-!
# Intersection services after the cyclic quotient comparisons

The exponent of the logarithmic index promise and all the request
types stay unchanged. Only the local charge for a projected question
grows. The actual quotient order is computed before listing it.
-/

namespace GI.Faithful

def Parameters.withPowers (p : Parameters) (e : ℕ) : Parameters :=
  {p with layers := WideQuotient.price e p.layers}

structure ResidualServices (p : Parameters) (d : ℕ) where
  cut : LargeCut p d
  ordinary : LargeTop p d
  projection : WideQuotient d p.index
  direct : LargeDirect d p.fallback

namespace ResidualServices

variable {p : Parameters} {d e : ℕ} (S : ResidualServices p d)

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

def remaining (e : ℕ) : Remaining (p.withPowers e) d where
  cut := ⟨S.cut.expand⟩
  ordinary := ⟨S.ordinary.expand⟩
  projection := S.projection.extend e
  direct := S.direct

theorem correct (h : S.Correct) : (S.remaining e).Correct where
  cut := h.cut
  ordinary := h.ordinary
  projection := S.projection.correct h.projection
  direct := h.direct

theorem priced (h : S.Priced) : (S.remaining e).Priced where
  cut := h.cut
  ordinary := h.ordinary
  projection := S.projection.priced h.projection
  direct := h.direct

end ResidualServices
end GI.Faithful
