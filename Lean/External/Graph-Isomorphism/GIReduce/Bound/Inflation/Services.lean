module

public import GIReduce.Bound.Inflation.Wreath
public import GIReduce.Bound.Inflation.Affine
public import GIReduce.Bound.Solvable.Services

@[expose] public section

/-!
# Services for small-index projection by normal sections

The projection procedure is replaced by a bounded affine solver and
the same direct service at a larger absolute degree exponent. Direct
intersection is uniform in the parameter, allowing logarithmic
inflation at individual calls. No top projection appears here.
-/

namespace GI.Faithful.Inflated

variable {k j d a b : ℕ} {p : Parameters}

def restrict (L : LargeDirect d j) (h : k ≤ j) : LargeDirect d k where
  run x hx := L.run x ⟨⟨hx.1.1,hx.1.2.1.trans
    (Nat.pow_le_pow_right (Scales.mk d).P_pos (Nat.succ_le_succ h)),hx.1.2.2⟩,hx.2⟩

theorem restrict_correct {L : LargeDirect d j} (h : k ≤ j) (hc : L.Correct) :
    (restrict L h).Correct := fun _ _ => hc _ _

theorem restrict_priced {L : LargeDirect d j} (h : k ≤ j) (hp : L.Priced a) :
    (restrict L h).Priced a := fun _ _ => hp _ _

def fallback (p : Parameters) (a : ℕ) := max p.fallback (exponentNeeded p.index a)

structure Services (p : Parameters) (d a b : ℕ) where
  cut : LargeCut p d
  ordinary : LargeTop p d
  affine : AffineSolver d p.index
  direct : LargeDirect d (fallback p a)

namespace Services

variable (S : Services p d a b)

structure Correct : Prop where
  cut : S.cut.Correct
  ordinary : S.ordinary.Correct
  direct : S.direct.Correct

structure Priced : Prop where
  cut : S.cut.Priced
  ordinary : S.ordinary.Priced
  affine : S.affine.Priced b
  direct : S.direct.Priced p.direct

variable (A : ∀ d, 5 ≤ d → Services p d a b)

def family : Family (exponentNeeded p.index a) :=
  fun d hd => restrict (A d hd).direct (le_max_right _ _)

theorem family_correct (hc : ∀ d hd, (A d hd).Correct) :
    ∀ d hd, (family A d hd).Correct :=
  fun d hd => restrict_correct _ (hc d hd).direct

theorem family_priced (hp : ∀ d hd, (A d hd).Priced) :
    ∀ d hd, (family A d hd).Priced p.direct :=
  fun d hd => restrict_priced _ (hp d hd).direct

end Services
end GI.Faithful.Inflated
