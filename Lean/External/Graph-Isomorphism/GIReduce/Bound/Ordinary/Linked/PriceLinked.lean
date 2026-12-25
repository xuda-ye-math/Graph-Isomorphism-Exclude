module

public import GIReduce.Bound.Ordinary.Linked.Finish

@[expose] public section

/-!
# Cost of linked matching for arbitrary external replies

The rooted matrix has exactly the square of the row count many
entries. Its compressed answers are merged before the one final
top table. All bounds are polynomials in the original size and
the designated scale.
-/

namespace GI.Faithful.Linked.Input

open GI.Bound GI.Faithful.Ordinary

variable {G Q : Type} [Group G] [Group Q] [DecidableEq G]
    {d m s k n l a : ℕ} (t : Input d m s k n G Q)
    (A : Parts t.S.rows (Fin l)) {j : Internal d} {F : Frame j}
    {c : Rules} {r : Tables.Rates} {p : Monomial}
    (T : Tables.Reduction r d) (R : t.Routed A F c r p a)
    (f : ∀ y : F.Request c, y.val.Reply)

def linkedWork (r : Tables.Rates) (p : Monomial) :=
  ((Perfect.raise p.asWork 2).product (branchWork r p)).plus
    ((Perfect.raise p.asWork (16+r.operation)).plus (Matching.work r p))

def linkedCalls (r : Tables.Rates) (p : Monomial) :=
  ((Perfect.raise p 2).product (walkCalls r p)).plus (Matching.calls r p)

theorem matrix_price (hd : 5 ≤ d) (hp : T.Priced) :
    (t.matrixQuery A T R).localCost f ≤ k^2 * (branchWork r p).eval (Scales.mk d).F j.measure ∧
    ((t.matrixQuery A T R).requests f).length ≤
      k^2 * (walkCalls r p).eval (Scales.mk d).P j.measure := by
  constructor
  · rw [matrixQuery,gather,Query.localCost_bind,Query.localCost,Nat.add_zero,
      Tables.Collect.localCost,← Tables.Layer.pairs_length]
    exact Query.map_sum_le _ _ _ fun x _ => (t.branch_priced A T R x.1 x.2 f hd hp).1
  rw [matrixQuery,gather,Query.requests_bind,Query.requests,List.append_nil,
    Tables.Collect.requests,← Tables.Layer.pairs_length]
  exact Query.flatMap_length_le _ _ _ fun x _ => (t.branch_priced A T R x.1 x.2 f hd hp).2

theorem linked_priced (hd : 5 ≤ d) (hp : T.Priced) :
    (t.linked A T R).localCost f ≤ (linkedWork r p).eval (Scales.mk d).F j.measure ∧
    ((t.linked A T R).requests f).length ≤
      (linkedCalls r p).eval (Scales.mk d).P j.measure := by
  obtain ⟨hu,hv⟩ := t.matrix_price A T R f hd hp
  obtain ⟨hw,hc⟩ := (t.bundle A).recover_priced T (t.bundled A R)
    (t.assembled A ((t.matrixQuery A T R).run f)) f hd hp
  have hn := (by decide : 2 ≤ 16).trans j.min_measure
  have hk : k ≤ t.width := le_of_lt t.dimensions.2.2.1
  have ht := R.width.trans (p.work_eval (sc := Scales.mk d) ((by decide : 2 ≤ 5).trans hd) _)
  rw [linked,Query.localCost_bind,Query.localCost,Query.requests_bind,List.length_append,
    Query.requests]
  constructor
  · apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
    rw [Monomial.product_eval,Perfect.raise_eval]
    apply Nat.add_le_add (hu.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (hk.trans ht) _)))
    apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).F_pos hn)
    rw [Perfect.raise_eval]
    exact Nat.add_le_add (Nat.pow_le_pow_left ht _) hw
  apply le_trans _ (Monomial.plus_eval _ _ (Scales.mk d).P_pos hn)
  rw [Monomial.product_eval,Perfect.raise_eval]
  exact Nat.add_le_add (hv.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left
    (hk.trans R.width) _))) hc

end GI.Faithful.Linked.Input
