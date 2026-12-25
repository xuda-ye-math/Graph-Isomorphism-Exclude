module

public import Isomorphism.First.Quartic.Projection.Inflation.Linear.Price

@[expose] public section

/-!
# Linear programs for both elementary cases

Both services can be called within the same comparison. The counter
and the saved continuation occupy two registers beyond the incoming
reserve. Singleton replies use the original numbered pair domain.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.Inflation.Linear

open GI.Faithful GI.Faithful.Layer Formula

structure SolvableCase (i : ℕ) extends Base i where
  hs : SolvableSection B.group U.group

structure VectorCase (i : ℕ) extends Base i where
  hs : B.NoSolvable U
  hw : allowance d N < B.width U

variable {k i r : ℕ} {A : ∀ d, Inflated.AffineSolver d i} {ha : ∀ d, (A d).Priced r}

def SolvableCase.job (x : SolvableCase i) : Job i :=
  ⟨x.toBase,x.t.affineRate,x.t.leaves x.B x.U x.hs x.v⟩

def VectorCase.job (A : ∀ d, Inflated.AffineSolver d i) (ha : ∀ d, (A d).Priced r)
    (x : VectorCase i) : Job i :=
  ⟨x.toBase,(projectedCap x.d x.N)^r,
    Inflated.leaves x.t x.h.1.1.1 x.he x.B x.U x.hb (v := x.v) (A x.d) (ha x.d)⟩

theorem SolvableLeaf.service (E : SolvableLeaf k i) :
    HasLeaf k (SolvableCase.job (i := i)) := by
  intro β e j p hv
  refine ⟨E.code,_,(Poly.const E.C).mul (Walk.pow_poly E.b),?_⟩
  intro a n hn _ s hd hs
  let x := e a
  dsimp only
  rw [Job.reply _ _ _ (hv a)]
  exact (E.run x.d x.hd x.N x.t x.h x.he x.B x.U x.hb x.hs x.v (j a) (p a)
    (hv a).1 (hv a).2 s hd hs).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))

theorem VectorLeaf.service (E : VectorLeaf k i A ha) :
    HasLeaf k (VectorCase.job A ha) := by
  intro β e j p hv
  refine ⟨E.code,_,(Poly.const E.C).mul (Walk.pow_poly E.b),?_⟩
  intro a n hn _ s hd hs
  let x := e a
  dsimp only
  rw [Job.reply _ _ _ (hv a)]
  exact (E.run x.d x.hd x.N x.t x.h x.he x.B x.U x.hb x.v x.hs x.hw (j a) (p a)
    (hv a).1 (hv a).2 s hd hs).mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hn _))

def basic (E : SolvableLeaf (k+2) i) : BasicLinearProgram k i := Classical.choice (by
  obtain ⟨code,C,b,run⟩ := Job.priced _ E.service
  refine ⟨code,C,b,?_⟩
  intro d hd N t h he B U hb _ hs v z hz s hreg hclean
  exact run ⟨⟨d,hd,N,t,h,he,B,U,hb,v,z,hz⟩,hs⟩ s hreg hclean)

def vector (E : VectorLeaf (k+2) i A ha) : VectorProgram k i A ha := Classical.choice (by
  obtain ⟨code,C,b,run⟩ := Job.priced _ E.service
  refine ⟨code,C,b,?_⟩
  intro d hd N t h he B U hb _ v hs hw z hz s hreg hclean
  exact run ⟨⟨d,hd,N,t,h,he,B,U,hb,v,z,hz⟩,hs,hw⟩ s hreg hclean)

end GI.RAM.QuarticProjection.Inflation.Linear
