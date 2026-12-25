module

public import GIReduce.Auxiliary.Common.State

@[expose] public section

/-!
# One executable restoration step

The two new history restrictions are tested against the old target.
Their accepted identity lifts move the target into the intersection.
The corrected generator lists are reused without further lifting.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

namespace Regular

variable {M : Type*} [Ring M] [Algebra F M] (R : Regular F V M)
variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)

variable {R A B} {n t : ℕ} (f : R.Endpoint A n t) (g : R.flip.Endpoint B n t)
    (T : Set (G × H))

variable [Finite M]
namespace Record

variable {f g T} {C : Subalgebra F M} (z : Record f g T C)

def change {S : R.Supports A} {D : Subalgebra F M}
    (l : S.Lifts C) (he : S.labels C = S.labels D) : S.Lifts D where
  pairs := l.pairs
  valid a ha := he ▸ l.valid a ha
  full := l.full

variable [DecidableEq F]

def combine
    (l : f.support.Origin (other g.support C) z.target f.gens)
    (r : g.support.Origin (f.support.span C).op (turn z.target) g.gens) :
    Record f g T (meetSpans f.support g.support C) := by
  have h := restore f.support g.support C z.inside l.identity r.as_left.1 l.shift r.as_left.2
  exact ⟨z.intersectionRows,_,h.2,z.exact.trans h.1,
    change l.lifts (first_labels _ _ _),change r.lifts (second_labels _ _ _),
    l.order,r.order⟩

variable [Finite (RowEnd F V)]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def step : Failure A B R.x T n ⊕ Record f g T (meetSpans f.support g.support C) := by
  have h := z.exact.trans (necessary f.support g.support C z.inside)
  match probe f g T d z.rightRows z.leftRows z.target z.target z.target h with
  | .inl bad => exact .inl bad
  | .inr out => exact .inr (z.combine out.1 out.2)

end Record

end Regular

end GI.Auxiliary.Common
