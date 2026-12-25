module

public import GIReduce.Bound.Layers.Residual
public import GIReduce.Bound.Cyclic.Reduced

@[expose] public section

/-!
# Intersection services after the affordable normal layers

Only the layer work price changes. The request geometries, descent
thresholds and all other service types remain the same.
-/

namespace GI.Faithful

def Parameters.withLayers (p : Parameters) (e : ℕ) : Parameters :=
  {p with layers := LargeProjection.price e p.layers}

structure LayerServices (p : Parameters) (d : ℕ) where
  cut : LargeCut p d
  ordinary : LargeTop p d
  projection : LargeProjection d p.index
  direct : LargeDirect d p.fallback

namespace LayerServices

variable {d e : ℕ} {p : Parameters} (S : LayerServices p d)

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

def lowered (h : S.Correct) (e : ℕ) : OrdinaryServices (p.withLayers e) d where
  cut := ⟨S.cut.expand⟩
  ordinary := ⟨S.ordinary.expand⟩
  projection := S.projection.extend h.projection e
  direct := S.direct

theorem correct (h : S.Correct) : (S.lowered h e).Correct where
  cut := h.cut
  ordinary := h.ordinary
  projection := S.projection.correct h.projection
  direct := h.direct

theorem priced (h : S.Correct) (hp : S.Priced) : (S.lowered h e).Priced where
  cut := hp.cut
  ordinary := hp.ordinary
  projection := S.projection.priced h.projection hp.projection
  direct := hp.direct

end LayerServices
end GI.Faithful
