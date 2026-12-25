module

public import GIReduce.Algebra.Finite.Cost.Affine
public import GIMachine.Quartic.Solvable.Join.Rules

@[expose] public section

/-!
# Wire semantics of the affine split

Only the quotient answer determines the branch. On success the
extension of the lower answer is the exact shift used by the return
command, before any generator list is shortened.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Solvable.Control.Join

open Derivation Formula Image GI.FiniteAlgebra.Transport

open GI.FiniteAlgebra.Dispatch (Result)

variable (X : Job) (C : X.N.Cut) (a d : ℕ)
    (low : ∀ R : C.lower.Section, ∀ y : GI.FiniteAlgebra.Dispatch.Affine R.frame,
      Result y.solutions 0 a)
    (upper : ∀ R : C.upper.Section, ∀ y : GI.FiniteAlgebra.Dispatch.Affine R.frame,
      Result y.solutions 0 d)

open GI.FiniteAlgebra.Dispatch.Cost (cases_none cases_some along)

theorem none_answer (h : (upper .all (X.x.onQuotient C)).answer = none) :
    (X.x.split C a d low upper).answer = none := by
  unfold GI.FiniteAlgebra.Dispatch.Affine.split
  erw [cases_none h,along h]

theorem some_answer (b : GeneratorCoset X.N.G)
    (hb : b.solutions = (X.x.onQuotient C).solutions)
    (h : (upper .all (X.x.onQuotient C)).answer = some b) :
    (X.x.split C a d low upper).answer =
      GI.FiniteAlgebra.Dispatch.Result.shift (listGroup b.generators).subtype b.rep
        (low (.inside b.generators) (X.x.residual C b hb)).answer := by
  unfold GI.FiniteAlgebra.Dispatch.Affine.split
  erw [cases_some h,along h]
  rfl

end GI.RAM.First.Quartic.Inflation.Solvable.Control.Join
