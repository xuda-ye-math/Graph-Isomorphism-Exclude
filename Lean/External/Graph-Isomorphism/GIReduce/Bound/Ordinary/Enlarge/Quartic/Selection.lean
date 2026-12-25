module

public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Reserve
public import GIReduce.Vector.Homogeneous.Quartic.System.Relative

@[expose] public section

/-!
# Charging a restriction search and the induced partition

The input to the partition algorithm is either a small-index cyclic
certificate or the listed isotypic labels of a normal restriction.
The subsequent grouping and search for a primitive quotient use the
actual generators of the permutation cover.
-/

noncomputable section

namespace GI.Faithful.Ordinary.Frame.Quartic

open GI.Bound GI.Vector.Homogeneous

variable {d e p u w v : ℕ} {j : Internal d} {R : Frame j} {t : Raised.Plan}
    {find : Monomial} {q : Rules} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}

structure Restriction (A : Relative N u w v) (limit : ℕ) where
  test : A.Test
  cost : ℕ
  priced : cost ≤ limit

abbrev Search (R : Frame j) (t : Raised.Plan) (e : ℕ) (find : Monomial) :=
  ∀ {p u w v : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    (N : GI.Vector.Affine.Frame.{0,0} p P d) (A : Relative N u w v),
    N.Bounds (vectorSize t j) → A.roots.length ≤ (vectorSize t j)^12 →
    Mixed.Reached R e A.profile →
      Restriction A (find.eval (GI.Quartic.workScale d) (vectorSize t j))

def Restriction.decide (hd : 5 ≤ d) (budget : Reserve.Grants t find q j)
    (A : Relative N u w v) (hn : N.Bounds (vectorSize t j))
    (a : Restriction A (find.eval (GI.Quartic.workScale d) (vectorSize t j))) :
    VectorDecision A (localWork t.other j) where
  outcome := A.decideSystem a.test
  cost := a.cost + A.testPrice a.test
  priced := (Nat.add_le_add a.priced (A.test_price a.test hn)).trans
    ((Reserve.test_bound hd t j find ((by decide : 2 ≤ 16).trans hn.large)).trans budget.test)

def select (hd : 5 ≤ d) (budget : Reserve.Grants t find q j) (get : Search R t e find) :
    VectorTest R t e :=
  fun N A hn hr path => Restriction.decide hd budget A hn (get N A hn hr path)

end GI.Faithful.Ordinary.Frame.Quartic
