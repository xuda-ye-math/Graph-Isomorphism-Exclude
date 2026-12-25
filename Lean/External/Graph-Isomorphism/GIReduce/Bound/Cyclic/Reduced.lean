module

public import GIReduce.Bound.Cyclic.Ordinary
public import GIReduce.Bound.Cyclic.Ledger
public import GIReduce.Bound.Cyclic.Services

@[expose] public section

/-!
# Removing all nontrivial cyclic layers from the projection service

The external algorithm only receives ordinary questions with an empty
cyclic list. The enlargement and the lift use the same permutation
cover. The proof of correctness is used to certify membership in the
matching subgroup before the affine tests.
-/

namespace GI.Faithful

open GI.Bound

variable {d k e : ℕ} {a : Monomial}

namespace OrdinaryProjection

variable (A : OrdinaryProjection d k) (ha : A.Correct)

def extend (e : ℕ) : WideQuotient d k where
  run n t h :=
    let hs := t.plain_small h.1.1.1
    let z := A.solve e (n ^ 13) t.plain hs t.plain_empty
    let hr := (A.good (e := e) ha hs t.plain_empty).1
    ((t.matched hr).finish,z.2 + AffineWork.fee e n t hr)

theorem correct : (A.extend ha e).Correct :=
  fun _ t h => t.after_plain (A.good (e := e) ha (t.plain_small h.1.1.1) t.plain_empty).1

def envelope (e : ℕ) (p : Monomial) :=
  ((price e p).substitute ⟨0,13⟩).plus (AffineWork.charge e)

theorem bound (hd : 5 ≤ d) (hp : A.Priced a) : (A.extend ha e).Priced (envelope e a) := by
  intro n t h
  have hh := h.1.1.1
  have h₂ := (by decide : 2 ≤ 16).trans (t.min_measure.trans hh.1)
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos h₂)
  rw [Monomial.substitute_eval,show (Monomial.mk 0 13).eval (Scales.mk d).F n = n ^ 13 by
    simp [Monomial.eval]]
  exact Nat.add_le_add (A.priced hd hp (t.plain_small hh) t.plain_empty)
    (AffineWork.priced t hh.1 _)

end OrdinaryProjection

def Parameters.withOrdinary (p : Parameters) (e : ℕ) : Parameters :=
  {p with layers := OrdinaryProjection.envelope e p.layers}

structure OrdinaryServices (p : Parameters) (d : ℕ) where
  cut : LargeCut p d
  ordinary : LargeTop p d
  projection : OrdinaryProjection d p.index
  direct : LargeDirect d p.fallback

namespace OrdinaryServices

variable {p : Parameters} (S : OrdinaryServices p d)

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

def residual (h : S.Correct) (e : ℕ) : ResidualServices (p.withOrdinary e) d where
  cut := ⟨S.cut.expand⟩
  ordinary := ⟨S.ordinary.expand⟩
  projection := S.projection.extend h.projection e
  direct := S.direct

theorem correct (h : S.Correct) : (S.residual h e).Correct where
  cut := h.cut
  ordinary := h.ordinary
  projection := S.projection.correct h.projection
  direct := h.direct

theorem priced (hd : 5 ≤ d) (h : S.Correct) (hp : S.Priced) : (S.residual h e).Priced where
  cut := hp.cut
  ordinary := hp.ordinary
  projection := S.projection.bound h.projection hd hp.projection
  direct := hp.direct

end OrdinaryServices
end GI.Faithful
