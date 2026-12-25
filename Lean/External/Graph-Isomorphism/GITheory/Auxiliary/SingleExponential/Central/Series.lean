module

public import GITheory.Auxiliary.SingleExponential.Central.Representation
public import GITheory.Auxiliary.SingleExponential.Central.Dimension

@[expose] public section

/-!
# Small prescribed-scalar representations along a large alternating series

A realization assigns a lift-matrix class to each base element. It can
be evaluated on any chosen lifts, including arbitrary changes of the
generator list. At a layer we recurse only on the complement.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Matrix.GeneralLinearGroup Subgroup

variable {F G E : Type} [Field F] [Group G] [Group E]

open Forest GI.Height
open scoped Layer

variable {A : Type} [Group A] (D : Extension F E G) (f : A →* G)

structure Realization where
  I : Type
  [enum : Fintype I]
  [test : DecidableEq I]
  [inhabited : Nonempty I]
  lift : A →* D.Class I
  down : (D.down I).comp lift = f

attribute [instance] Realization.enum Realization.test Realization.inhabited

namespace Realization

variable {D f} (r : Realization D f)

theorem project (a : A) : D.down r.I (r.lift a) = f a := DFunLike.congr_fun r.down a

def value (a : A) (x : E) (h : D.p x = f a) := D.value (r.lift a) x (h.trans (r.project a).symm)

theorem pair_value (a : A) (x : E) (h : D.p x = f a) :
    D.pair x (r.value a x h) = r.lift a := D.recover _ _ _

theorem product (a b : A) (x y : E) (h : D.p x = f a) (k : D.p y = f b) :
    r.value (a*b) (x*y) (by rw [map_mul,map_mul,h,k]) = r.value a x h * r.value b y k := by
  apply D.injective (x*y)
  rw [r.pair_value,← D.pair_mul,r.pair_value,r.pair_value,map_mul]

theorem prescribed (x : D.p.ker) :
    r.value 1 x.val (by rw [MonoidHom.mem_ker.mp x.property,map_one]) = scalar r.I (D.χ x) := by
  apply D.injective x.val
  rw [r.pair_value,map_one,D.diagonal_one]

end Realization

theorem series {A : Type} [Group A] [Finite A] [DecidableEq F] (f : A →* G) (hs : Series A) :
    ∃ r : Realization D f, Nat.card r.I ≤ 2 ^ mass A := by
  cases subsingleton_or_nontrivial A with
  | inl h =>
    have he : (D.down Unit).comp (1 : A →* D.Class Unit) = f := by
      apply MonoidHom.ext
      intro a
      rw [Subsingleton.elim a 1,map_one,map_one]
    refine ⟨⟨Unit,1,he⟩,?_⟩
    change Nat.card Unit ≤ _
    rw [Nat.card_eq_fintype_card,Fintype.card_unit]
    exact Nat.one_le_pow _ _ (by decide)
  | inr h =>
    obtain ⟨L⟩ := Layer.exists_of_series hs
    obtain ⟨r,hr⟩ := series (f.comp L.K.subtype) (L.series hs)
    obtain ⟨t,ht,_,_⟩ := L.representation D f r.lift r.down
    exact ⟨⟨L.Basis × r.I,t,ht⟩,L.dimension hr⟩
termination_by Nat.card A
decreasing_by exact L.smaller

end GI.Auxiliary.SingleExponential.Central
