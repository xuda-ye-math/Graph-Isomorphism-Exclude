module

public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Rates
public import GIReduce.Vector.Homogeneous.Quartic.Cyclic.Compute

@[expose] public section

/-!
# Charging the bounded class-two walk

Each visited state pays for its center scan and reserves the growth
operations. A homogeneous center also reserves the final residual
test. The walk follows the smaller index returned by the actual round.
-/

namespace GI.Vector.Homogeneous.Relative

set_option exponentiation.threshold 1024

open GI.Quartic GI.Bound GI.Tables GI.FiniteAlgebra.PermutationProgram
open GI.Vector.Homogeneous.Terminal.Radical

variable {p d n u w t : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : GI.Vector.Affine.Frame.{0,0} p P d} {A : Relative N u w t}

def growthPrice : Monomial := ⟨520,520⟩
def roundPrice : Monomial := scanPrice.plus (growthPrice.plus preparePrice)
def walkPrice : Monomial := (Monomial.mk 0 13).product roundPrice

def growthCost (A : Relative N u w t) :=
  CoreRates.stage d (Fintype.card P) N.width u N.gens.length A.roots.length

theorem growth_priced (A : Relative N u w t) (hd : 5 ≤ d)
    (hn : N.Bounds n) (hr : A.roots.length ≤ n^12) :
    A.growthCost ≤ growthPrice.eval (workScale d) n := by
  let B := ExpenseBase.size d hn.large
  have h := ExpenseBase.measure d hn.large
  have hu : u ≤ N.dimension := by
    obtain ⟨M,_,he⟩ := A.model
    rw [N.dimension_eq,← he]
    exact LinearMap.finrank_le_finrank_of_injective M.diagonal_injective
  have hr' := compute_priced hd hn.large hn.degree
  rw [computePrice,← ExpenseBase.value d hn.large 320] at hr'
  rw [growthPrice,← ExpenseBase.value d hn.large 520]
  exact CoreRates.stage_le (B := B) (hn.degree.trans (Nat.pow_le_pow_left h 6))
    (hn.width.trans (Nat.pow_le_pow_left h 6))
    ((hu.trans hn.dimension).trans (Nat.pow_le_pow_left h 6))
    (hn.gens.trans (Nat.pow_le_pow_left h 12)) (hr.trans (Nat.pow_le_pow_left h 12)) hr'

namespace CoreSearch

variable [DecidableEq P] (s : A.CoreSearch)

def finishCost : ℕ :=
  match ht : (A.candidateOf (innerCenter s.E) s.stage.center_normal s.base.gens s.base.image).scan with
  | some _ => 0
  | none =>
    let h := (A.candidateOf_none _ s.stage.center_normal _ s.base.image).mp ht
    A.prepareCost s.base.gens (s.central h).gens

def roundCost : ℕ := A.scanCost s.base.gens + (A.growthCost + s.finishCost)

def walkCost : (m : ℕ) → (s : A.CoreSearch) → Nat.log 2 s.E.index < m → ℕ
  | 0,_,h => False.elim (Nat.not_lt_zero _ h)
  | m+1,s,h =>
    s.roundCost +
      match s.round with
      | .inl _ => 0
      | .inr v => walkCost m v.val (lt_of_lt_of_le v.property (Nat.le_of_lt_succ h))

theorem finish_priced (hd : 5 ≤ d) (hn : N.Bounds n) :
    s.finishCost ≤ preparePrice.eval (workScale d) n := by
  unfold finishCost
  split
  · exact Nat.zero_le _
  exact A.prepare_priced hd hn _ s.base.short _ (CoreRows.short _)

theorem round_priced (hd : 5 ≤ d) (hn : N.Bounds n) (hr : A.roots.length ≤ n^12) :
    s.roundCost ≤ roundPrice.eval (workScale d) n := by
  have hn' := (by decide : 2 ≤ 16).trans hn.large
  exact (Nat.add_le_add (A.scan_priced hd hn _ s.base.short)
    ((Nat.add_le_add (A.growth_priced hd hn hr) (s.finish_priced hd hn)).trans
      (Monomial.plus_eval _ _ (work_pos d) hn'))).trans
        (Monomial.plus_eval _ _ (work_pos d) hn')

theorem walk_priced (hd : 5 ≤ d) (hn : N.Bounds n) (hr : A.roots.length ≤ n^12)
    (m : ℕ) (h : Nat.log 2 s.E.index < m) :
    walkCost m s h ≤ m * roundPrice.eval (workScale d) n := by
  induction m generalizing s with
  | zero => exact (Nat.not_lt_zero _ h).elim
  | succ m ih =>
    rw [walkCost,Nat.succ_mul,Nat.add_comm (m * _)]
    apply Nat.add_le_add (s.round_priced hd hn hr)
    split
    · exact Nat.zero_le _
    exact ih _ _

end CoreSearch

variable [DecidableEq P] (A : Relative N u w t)

def coreWalkCost :=
  let s := CoreSearch.initial A A.denominator A.denominator_eq
  CoreSearch.walkCost (Fintype.card P ^ 2 + 1) s (Nat.lt_succ_of_le s.height)

theorem coreWalk_priced (hd : 5 ≤ d) (hn : N.Bounds n) (hr : A.roots.length ≤ n^12) :
    A.coreWalkCost ≤ walkPrice.eval (workScale d) n := by
  have hn' := (by decide : 2 ≤ 16).trans hn.large
  have hm : Fintype.card P ^ 2 ≤ n^12 :=
    (Nat.pow_le_pow_left hn.degree 2).trans_eq (pow_mul _ 6 2).symm
  have he : Fintype.card P ^ 2 + 1 ≤ n^13 :=
    Size.plus hn' hm (Size.one ((by decide : 1 ≤ 2).trans hn'))
  rw [walkPrice,Monomial.product_eval]
  apply (CoreSearch.walk_priced _ hd hn hr _ _).trans
  apply Nat.mul_le_mul_right
  simpa only [Monomial.eval,pow_zero,one_mul] using he

end GI.Vector.Homogeneous.Relative
