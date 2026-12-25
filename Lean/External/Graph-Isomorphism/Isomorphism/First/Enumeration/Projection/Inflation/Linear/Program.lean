module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Program
public import GIReduce.Bound.Enumeration.Inflation.Scale
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Dispatch
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Leaf
public import Isomorphism.First.Enumeration.Projection.Inflation.Linear.Price
public import Isomorphism.First.Enumeration.Projection.Inflation.Walk.Interface

@[expose] public section

/-!
# Linear programs for both elementary cases
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Faithful GI.Faithful.Layer Formula

variable {k i r : ℕ} {A : ∀ d, Inflated.AffineSolver d i} {ha : ∀ d, (A d).Priced r}

theorem EnumerationSolvableLeaf.enumerationService (E : EnumerationSolvableLeaf k i) :
    EnumerationHasLeaf k (SolvableCase.job (i := i)) := by
  intro β e j p hv
  refine ⟨E.code,_,(Poly.const E.C).mul (Walk.pow_poly E.b),?_⟩
  intro a n hn _ s hd hs
  let x := e a
  dsimp only
  rw [Job.reply _ _ _ (hv a)]
  exact (E.run x.d x.hd x.N x.t x.h x.he x.B x.U x.hb x.hs x.v (j a) (p a)
    (hv a).1 (hv a).2 s hd hs).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))

theorem EnumerationVectorLeaf.enumerationService (E : EnumerationVectorLeaf k i A ha) :
    EnumerationHasLeaf k (VectorCase.job A ha) := by
  intro β e j p hv
  refine ⟨E.code,_,(Poly.const E.C).mul (Walk.pow_poly E.b),?_⟩
  intro a n hn _ s hd hs
  let x := e a
  dsimp only
  rw [Job.reply _ _ _ (hv a)]
  exact (E.run x.d x.hd x.N x.t x.h x.he x.B x.U x.hb x.v x.hs x.hw (j a) (p a)
    (hv a).1 (hv a).2 s hd hs).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))

def enumerationBasic (E : EnumerationSolvableLeaf (k+2) i) : EnumerationBasicLinearProgram k i := Classical.choice (by
  obtain ⟨code,C,b,run⟩ := Job.enumerationPriced _ E.enumerationService
  refine ⟨code,C,b,?_⟩
  intro d hd N t h he B U hb _ hs v z hz s hreg hclean
  exact run ⟨⟨d,hd,N,t,h,he,B,U,hb,v,z,hz⟩,hs⟩ s hreg hclean)

def enumerationVector (E : EnumerationVectorLeaf (k+2) i A ha) : EnumerationVectorProgram k i A ha := Classical.choice (by
  obtain ⟨code,C,b,run⟩ := Job.enumerationPriced _ E.enumerationService
  refine ⟨code,C,b,?_⟩
  intro d hd N t h he B U hb _ v hs hw z hz s hreg hclean
  exact run ⟨⟨d,hd,N,t,h,he,B,U,hb,v,z,hz⟩,hs,hw⟩ s hreg hclean)

end GI.RAM.QuarticProjection.Inflation.Linear
