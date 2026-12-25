module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Service
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Affine.Bounds
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Leaf

@[expose] public section

/-!
# A bit bound for a solvable singleton service
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Faithful GI.Faithful.Layer GI.Tables ShortRead Formula
open GI.Enumeration.Inflation (capacity enough)

namespace SolvableCall

theorem enumerationBound {i : ℕ} (x : SolvableCall) (hd : 5 ≤ x.d) (h : BeyondPowers i x.N x.t) :
    x.input.length+1 ≤ (capacity x.d i x.N)^11 := by
  have hC := enough (d := x.d) i (x.t.min_measure.trans h.1.1.1.1)
  exact Size.plus (by omega) (Affine.request_bound_enumeration hd h x.B x.U x.j x.a x.hl)
    (Size.one (by omega : 1 ≤ capacity x.d i x.N))

def enumerationLeaf (k i : ℕ) (ok : FormulaAnswer) : EnumerationSolvableLeaf k i := Classical.choice (by
  obtain ⟨P,A,b,hp⟩ := intrinsic ok
  refine ⟨P k,A,11*b,?_⟩
  intro d hd N t h _ B U _ hs v j a e hl s _ hclean
  let x : SolvableCall := ⟨d,N,t,B,U,hs,v,j,a,e,hl⟩
  apply (hp k x s hclean).mono
  rw [Nat.pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (x.enumerationBound hd h) _))

end SolvableCall
end GI.RAM.QuarticProjection.Inflation.Linear
