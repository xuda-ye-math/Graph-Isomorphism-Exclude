module

public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Solvable
public import GIReduce.Algebra.Finite.Cost.Transition.Effective
public import GIReduce.Bound.Ordinary.Enlarge.Quartic.Relative

@[expose] public section

/-!
# Expanded costs for the two solvable computations

The effective affine transition schedule includes the full internal
decomposition tree. The kernel probe uses coordinates on the operator
algebra, so both its generators and its tests are bounded here.
-/

namespace GI.Vector.Homogeneous.Relative

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport GI.Tables GI.Bound

set_option exponentiation.threshold 32768

variable {p d u w v n e : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d}
    {A : Relative N u w v} {C : Split.Cyclic A.top.ker d u}

theorem vector_degree {t : Raised.Plan} (budget : Mixed.Budget t e) (j : Internal d) :
    d ≤ Quartic.vectorSize t j := by
  have hs := budget.sparse
  simp only [GI.Simple.sparseExponent] at hs
  have he : 2*e ≠ 0 := by omega
  have hn := j.min_measure
  have h : d ≤ (Mixed.power e).eval (Scales.mk d).P j.measure := by
    apply le_trans _ (Nat.le_mul_of_pos_right _ (pow_pos (by omega : 0 < j.measure) _))
    exact ((Nat.le_add_right d 2).trans (Scales.mk d).degree_le_P).trans (Nat.le_self_pow he _)
  have ha : d ≤ (Mixed.packet e).eval (Scales.mk d).P j.measure := by
    rw [Mixed.packet,Monomial.substitute_eval,Monomial.eval,pow_zero,one_mul]
    exact h.trans (Nat.le_self_pow (by decide) _)
  rw [Quartic.vectorSize,OrbitSolver.domain,Monomial.substitute_eval,copySize,Monomial.eval,
    pow_zero,one_mul]
  exact ((ha.trans (budget.domain d j.measure)).trans
    (Nat.le_self_pow (by decide) _)).trans (Nat.le_self_pow (by decide) _)

theorem expand {M : Dispatch.Frame.{0,0} p P} [DecidableEq P] (x : Dispatch.Affine M)
    (h : N.Bounds n) (hd : d ≤ n) (hw : M.width ≤ n^13)
    (hl : M.points.length ≤ n^6) (hg : M.gens.length ≤ n^12) :
    Dispatch.Cost.Transition.affine x ≤ n^26715 := by
  have h2 := (by decide : 2 ≤ 16).trans h.large
  have hn : n ≤ n^13 := Nat.le_self_pow (by decide) _
  have hb := Dispatch.Cost.Transition.affine_bound x (h.large.trans hn)
    ((h.characteristic.trans hd).trans hn) (Size.up h2 h.degree (by decide))
    hw (Size.up h2 hl (by decide)) (Size.up h2 hg (by decide))
  exact hb.trans_eq (pow_mul n 13 2055).symm

namespace LiftList

variable (S : LiftList A C)

theorem width : S.frame.width ≤ N.width^2 + 1 := by
  have ht := (representation A C).opCoordinates_length S.subgroupList N.coords S.subgroup_generated
  have h : N.coords.gens.length * N.coords.tests.length ≤ N.width^2 := by
    rw [sq]
    exact Nat.mul_le_mul (le_max_left _ _) (le_max_right _ _)
  exact max_le (ht.1.trans (Nat.succ_le_succ h)) (ht.2.le.trans (h.trans (Nat.le_succ _)))

theorem generators : S.frame.gens.length ≤ Fintype.card P ^ 2 := by
  change S.subgroupList.length ≤ _
  rw [subgroupList,asMembers,List.length_map,List.length_attach]
  exact S.short

variable [DecidableEq P]

def units := Dispatch.Cost.Transition.affine S.equation

theorem units_le (h : N.Bounds n) (hd : d ≤ n) : S.units ≤ n^26715 := by
  have h2 := (by decide : 2 ≤ 16).trans h.large
  apply expand _ h hd _ h.points
  · exact S.generators.trans ((Nat.pow_le_pow_left h.degree 2).trans_eq (pow_mul n 6 2).symm)
  exact S.width.trans (Size.plus h2 ((Nat.pow_le_pow_left h.width 2).trans_eq
    (pow_mul n 6 2).symm) (Size.one (by omega)))

end LiftList

namespace Direct

variable [DecidableEq P] (hs : Group.IsSolvable N.action.left.range) (y : N.VectorPair)

def units := Dispatch.Cost.Transition.affine (equation hs y)

theorem units_le (h : N.Bounds n) (hd : d ≤ n) : units hs y ≤ n^26715 :=
  expand (equation hs y) h hd
    (Size.up ((by decide : 2 ≤ 16).trans h.large) h.width (by decide)) h.points h.gens

end Direct

end GI.Vector.Homogeneous.Relative
