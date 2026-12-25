module

public import Isomorphism.SingleExponential.Projection.Linear.Price

@[expose] public section

/-!
# Linear programs for both elementary cases

Both modes invoke the same service. The counter
and the saved continuation occupy two registers beyond the incoming
reserve. Singleton replies use the original numbered pair domain.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear

open GI.Faithful GI.Faithful.Layer Formula

variable {k i : ℕ} {A : ∀ d, Inflated.AffineSolver d i}

def application (A : ∀ d, Inflated.AffineSolver d i) (x : Base i) : Job i :=
  ⟨x,GI.SingleExponential.Inflation.reserve x.d x.N,
    GI.SingleExponential.Inflation.leaves x.t x.h x.he x.B x.U x.hb (v := x.v) (A x.d)⟩

theorem VectorLeaf.service (E : VectorLeaf k i A) :
    HasLeaf k (application A) := by
  intro β e j p hv
  refine ⟨E.code,_,(Poly.const E.C).mul (GI.RAM.QuarticProjection.Inflation.Walk.pow_poly E.b),?_⟩
  intro a n hn _ s hd hs
  let x := e a
  dsimp only
  rw [Job.reply _ _ _ (hv a)]
  exact (E.run x.d x.hd x.N x.t x.h x.he x.B x.U x.hb x.v (j a) (p a)
    (hv a).1 (hv a).2 s hd hs).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))

def vector (E : VectorLeaf (k+2) i A) : VectorProgram k i A := Classical.choice (by
  obtain ⟨code,C,b,run⟩ := Job.priced _ E.service
  refine ⟨code,C,b,?_⟩
  intro d hd N t h he B U hb _ v z hz s hreg hclean
  exact run ⟨d,hd,N,t,h,he,B,U,hb,v,z,hz⟩ s hreg hclean)

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear
