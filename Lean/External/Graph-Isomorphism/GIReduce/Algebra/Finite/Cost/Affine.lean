module

public import GIReduce.Algebra.Finite.Cost.Main
public import GIReduce.Algebra.Finite.Affine.Transport

@[expose] public section

/-!
# The affine call tree

The quotient call is always made. Its actual answer determines whether
the restricted cocycle on the lower subspace has to be solved as well.
-/

namespace GI.FiniteAlgebra.Dispatch.Cost

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] [DecidableEq P]

theorem cases_none {α β : Type*} {s : Option α} (hs : s = none)
    (f : s = none → β) (g : ∀ z, s = some z → β) :
    Option.casesOn (motive := fun t => s = t → β) s f g rfl = f hs := by
  subst s
  rfl

theorem cases_some {α β : Type*} {s : Option α} {v : α} (hs : s = some v)
    (f : s = none → β) (g : ∀ z, s = some z → β) :
    Option.casesOn (motive := fun t => s = t → β) s f g rfl = g v hs := by
  subst s
  rfl

theorem along {α β : Type*} {s t : α} (h : s = t)
    (f : s = t → β) :
    Eq.ndrec (motive := fun x => s = x → β) f h.symm rfl = f h := by
  subst t
  rfl

def affineModel (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] [DecidableEq P] (D rate : ℕ) :
    Model (Affine.engine.{u,v} p P D) rate 0 where
  zero _ _ _ := rfl
  scalar _ _ _ := rfl
  split N x _ C a b low high h _ l u := by
    change Report rate (Affine.split x C a b low high).work h
    let z := high .all (Affine.onQuotient x C)
    let t := u .all (Affine.onQuotient x C)
    unfold Affine.split
    cases hz : z.answer with
    | none =>
      rw [cases_none hz,along hz]
      exact t
    | some v =>
      rw [cases_some hz]
      erw [along hz]
      have hv : v.solutions = (Affine.onQuotient x C).solutions := by
        have he := z.correct
        rw [hz] at he
        exact he
      exact (l (.inside v.generators) (Affine.residual x C v hv)).join t

variable {rate : ℕ} (t : Tariff.{u,v} p P rate) (σ : Selector.{u,v} p P)
    {N : Frame.{u,v} p P}

def affine (x : Affine N) : Report rate (x.solve σ).work (4*N.dimension+2) :=
  (affineModel p P N.dimension rate).solve t σ N x le_rfl

end GI.FiniteAlgebra.Dispatch.Cost
