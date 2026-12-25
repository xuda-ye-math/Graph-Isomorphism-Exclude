module

public import GITheory.Group.Primitive.Triple

@[expose] public section

/-!
# Distinguishing pairs in a doubly transitive group

For a ternary orbit with section size s, exactly s(n-s) ordered pairs
complete one of two given points to a triple of the orbit and fail
to complete the other. Both degrees are at most s, so for a small
orbit there is a linear-size matching of witnesses.
-/

namespace GI.Primitive.Ternary

open scoped Classical

variable {X : Type*} [Fintype X] {H : Subgroup (Equiv.Perm X)}
    {R : X → X → X → Prop} (h : Ternary H R) (hd : Double H)
    {a b : X} (hab : a ≠ b)

def witness (R : X → X → X → Prop) (u v x y : X) := R x y u ∧ ¬ R x y v

include h hd hab

theorem row_le (u x : X) : count (fun y => R x y u) ≤ count (R a b) := by
  by_cases he : x = u
  · subst x
    rw [h.swap.left_empty]
    exact Nat.zero_le _
  · exact ((h.middle hd he).trans (h.uniform hd he hab)).le

theorem column_le (u y : X) : count (fun x => R x y u) ≤ count (R a b) := by
  by_cases he : y = u
  · subst y
    rw [h.flip.swap.left_empty]
    exact Nat.zero_le _
  · exact ((h.first hd he).trans (h.uniform hd he hab)).le

theorem total (u : X) : count (fun p : X × X => R p.1 p.2 u) =
    count (fun x => x ≠ u) * count (R a b) := by
  rw [count_prod]
  exact sum_offdiag (fun _ hx => (h.middle hd hx).trans (h.uniform hd hx hab))
    (h.swap.left_empty u)

theorem witness_count {u v : X} (huv : u ≠ v) :
    count (fun p : X × X => witness R u v p.1 p.2) =
      count (R a b) * (Fintype.card X - count (R a b)) := by
  let D (z : X) := count (fun p : X × X => witness R u z p.1 p.2)
  let s := count (R a b)
  have hdv (z : X) (hz : z ≠ u) : D z = D v := by
    obtain ⟨g, hgu, hgz⟩ := hd hz.symm huv
    apply count_equiv (Equiv.prodCongr g.val g.val)
    intro p
    change R p.1 p.2 u ∧ ¬ R p.1 p.2 z ↔ R (g.val p.1) (g.val p.2) u ∧
      ¬ R (g.val p.1) (g.val p.2) v
    rw [h.invariant g p.1 p.2 u, h.invariant g p.1 p.2 z, hgu, hgz]
  have hdu : D u = 0 := count_none fun _ hr => hr.2 hr.1
  have he (p : X × X) : count (fun z => witness R u z p.1 p.2) =
      if R p.1 p.2 u then Fintype.card X - s else 0 := by
    unfold witness
    rw [guarded_count]
    split
    · rename_i hp
      have hc : count (R p.1 p.2) = s := h.uniform hd (h.distinct hp).1 hab
      exact Nat.eq_sub_of_add_eq' (by rw [← hc]; exact count_compl _)
    · rfl
  apply Nat.eq_of_mul_eq_mul_left (count_ne_pos huv)
  calc
    _ = ∑ z, D z := (sum_offdiag hdv hdu).symm
    _ = ∑ p : X × X, count (fun z => witness R u z p.1 p.2) :=
      count_swap (fun z (p : X × X) => witness R u z p.1 p.2)
    _ = ∑ p : X × X, if R p.1 p.2 u then Fintype.card X - s else 0 :=
      Finset.sum_congr rfl (fun p _ => he p)
    _ = _ := by
      rw [weighted_count (fun p : X × X => R p.1 p.2 u), h.total hd hab u, mul_assoc]

theorem many (hp : 0 < count (R a b)) (hs : 2 * count (R a b) ≤ Fintype.card X)
    (hn : 2^96 < Fintype.card X) (u v : X) (huv : u ≠ v) :
    Many (witness R u v) := by
  apply many_of_dense _ _ hp _ _ _ hn
  · exact fun x => (count_mono fun _ h => h.1).trans (h.row_le hd hab u x)
  · exact fun y => (count_mono fun _ h => h.1).trans (h.column_le hd hab u y)
  · rw [h.witness_count hd hab huv, ← mul_assoc, mul_comm _ (Fintype.card X - _)]
    have he : Fintype.card X ≤ 4 * (Fintype.card X - count (R a b)) := by omega
    exact (Nat.mul_le_mul_right _ he).trans (by ring_nf; exact le_rfl)

theorem order {A : Type*} (f : A → Equiv.Perm X) (hf : Function.Injective f)
    (hp : 0 < count (R a b)) (hs : 2 * count (R a b) ≤ Fintype.card X)
    (hn : 2^96 < Fintype.card X)
    (hstable : ∀ g : A, ∀ x y z, R x y z ↔ R (f g x) (f g y) (f g z)) :
    Nat.card A ≤ 2^(2 * Fintype.card X) := by
  apply order_of_many f hf _ (h.many hd hab hp hs hn)
  intro g k u v x y hw hx hy hu
  have ht := (hstable g _ _ _).mp hw.1
  rw [hx, hy, hu] at ht
  exact hw.2 ((hstable k _ _ _).mpr ht)

end GI.Primitive.Ternary
