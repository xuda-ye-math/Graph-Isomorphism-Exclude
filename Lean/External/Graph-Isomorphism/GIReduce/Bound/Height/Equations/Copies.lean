module

public import GIReduce.Bound.Height.Equations.Pool

@[expose] public section

/-!
# Top-only questions in the original and doubled frames

Each copy has the same top as the parent. The old denominator keeps
the maximum local order unchanged or smaller. One substitution by a
size-only monomial therefore pays for both kinds of questions,
including the index bound when the top is trivial.
-/

namespace GI.Faithful.Ordinary.Frame

open GI.Bound

variable {d : ℕ} {j : Internal d} (F : Frame j)

def copySize : Monomial := ⟨0,15⟩

theorem selfScope : F.Scope F copySize := by
  refine ⟨?_,le_rfl,le_rfl⟩
  simpa [copySize,Monomial.eval] using Nat.le_self_pow (by decide : 15 ≠ 0) j.measure

theorem copyScope (z : GeneratorCoset F.Fiber) : F.Scope (F.originalFrame z) copySize := by
  refine ⟨?_,(F.paired_top _ F.bundled_start z).le,F.paired_maxLog _ F.bundled_start z⟩
  simpa [copySize,Monomial.eval] using (F.original_size z).trans (Router.duplicate j)

def simultaneous (c q : Rules) := c.pool (q.atRoot copySize)

def Router.simultaneous {a : ℕ} {r : Tables.Rates} {c : Rules}
    (R : Router j a r c) (q : Rules) : Router j a r (simultaneous c q) :=
  R.widen (RulesWithin.left _ _ _)

theorem first_allowed (c q : Rules) (x : F.Request q) :
    F.Allowed (simultaneous c q) x.val :=
  (RulesWithin.right j c _).allowed (F.selfScope.allowed q x.property)

theorem second_allowed (z : GeneratorCoset F.Fiber) (c q : Rules)
    (x : (F.originalFrame z).Request q) : F.Allowed (simultaneous c q) x.val :=
  (RulesWithin.right j c _).allowed ((F.copyScope z).allowed q x.property)

end GI.Faithful.Ordinary.Frame
