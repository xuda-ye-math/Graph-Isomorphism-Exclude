module

public import GIReduce.Bound.Ordinary.Elementary.Return

@[expose] public section

/-!
# The aggregate charge of a solvable section

Multiplication of the actual module orders telescopes over successive
sections, even when the prime changes. The number of residual requests
is bounded by the logarithm of the section order divided by the large
leaf threshold. All search and screening charges are bounded before
the residual services answer.
-/

namespace GI.Faithful.Ordinary.Elementary.Series

open GI.Faithful.Layer GI.Faithful.Inflated GI.Bound
open scoped IsMulCommutative GI.Faithful.Layer.Slice

variable {d k b : ℕ} {j : Internal d} {hd : 5 ≤ d} {F : Frame j}
    {B U : Slice (j.single hd).J} (he : F.Exact) (hu : U.group ≤ F.kernel)
    (A : AffineSolver d k) (ha : A.Priced b) (z : (j.single hd).Pairs)
    (hb : j.cover.denominator ≤ B.group) (s : Series U B) (f : Call.Answers F hd k)

include s in
theorem ascending : B.group ≤ U.group := by
  cases s with
  | done e => exact e.le
  | next w => exact w.strict.le.trans w.small

theorem fit :
    Nat.card B.group * (((walk he hu A ha z hb s).requests f).map Call.order).prod ≤
      Nat.card U.group := by
  induction s with
  | done e =>
    simp only [walk,Query.requests,List.map_nil,List.prod_nil,Nat.mul_one,e,le_refl]
  | @next B w v tail ih =>
    rw [walk,Query.requests,Query.requests_bind,List.map_append,List.prod_append,
      Nat.mul_comm _ (List.prod _),← Nat.mul_assoc]
    apply le_trans _ (ih (hb.trans w.strict.le))
    exact Nat.mul_le_mul_right _
      ((Nat.mul_le_mul_left _ (Call.product _ _ _ _ _ _ _)).trans_eq (B.card_mul _ w.strict.le))

theorem product :
    (((walk he hu A ha z hb s).requests f).map Call.order).prod ≤ Nat.card (B.factor U) := by
  apply Nat.le_of_mul_le_mul_left _ (Nat.card_pos (α := B.group))
  rw [B.card_mul U s.ascending]
  exact fit he hu A ha z hb s f

theorem large (l : List (Call F hd k)) :
    2 ^ (l.length * (d+2+Nat.clog 2 (j.single hd).measure)^k) ≤ (l.map Call.order).prod := by
  induction l with
  | nil => simp
  | cons q l ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,pow_add,List.map_cons,List.prod_cons]
    exact Nat.mul_le_mul (q.request.task.large.le.trans_eq q.request.task.order.symm) ih

theorem count :
    ((walk he hu A ha z hb s).requests f).length * (d+2+Nat.clog 2 (j.single hd).measure)^k ≤
      Nat.log 2 (Nat.card (B.factor U)) :=
  Nat.le_log_of_pow_le (by decide) ((large _).trans (product he hu A ha z hb s f))

def price (b : ℕ) := (Monomial.mk 0 4).plus ((Monomial.mk 0 2).product (Dispatch.price b))

theorem round_bound : s.rounds ≤ j.measure^2 :=
  ((Nat.le_add_right _ _).trans s.length).trans
    (U.rank_bound.trans (Nat.pow_le_pow_left j.degree_le_measure _))

theorem priced : (walk he hu A ha z hb s).localCost f ≤
    (price b).eval (Scales.mk d).F j.measure := by
  apply (cost he hu A ha z hb s f).trans
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos
    ((by decide : 2 ≤ 16).trans j.min_measure))
  rw [Monomial.product_eval]
  simp only [Monomial.eval,pow_zero,one_mul]
  refine Nat.add_le_add (s.search.trans ?_) (Nat.mul_le_mul_right _ s.round_bound)
  rw [show 4 = 2 + 2 from rfl,pow_add]
  exact Nat.mul_le_mul s.round_bound
    (U.rank_bound.trans (Nat.pow_le_pow_left j.degree_le_measure _))

end GI.Faithful.Ordinary.Elementary.Series
