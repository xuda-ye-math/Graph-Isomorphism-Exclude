module

public import Isomorphism.First.Quartic.Ordinary.Order.Factors

@[expose] public section

/-!
# Ceiling logarithms by comparisons of scaled orders

For a subgroup inclusion the quotient is exact. Its ceiling logarithm
is the number of failed comparisons against scaled denominator orders.
A faithful degree n bounds the number of comparisons by n squared.
-/

noncomputable section

namespace GI.Quartic.Large.Linear.Engine.Order

open GI.RAM GI.RAM.Formula GI.RAM.First GI.Faithful

theorem count_tests (x y m : ℕ) (hy : 0 < y) (hd : y ∣ x) (hm : x ≤ 2^m) :
    (∑ i ∈ Finset.range m, Image.bit (¬ x ≤ 2^i*y)) = Nat.clog 2 (x/y) := by
  let n := Nat.clog 2 (x/y)
  have hn : n ≤ m := Nat.clog_le_of_le_pow ((Nat.div_le_self _ _).trans hm)
  have eq (i : ℕ) : Image.bit (¬ x ≤ 2^i*y) = if i < n then 1 else 0 := by
    have he : x ≤ 2^i*y ↔ x/y ≤ 2^i := by
      conv_rhs => rw [← mul_le_mul_iff_left₀ hy, Nat.div_mul_cancel hd]
    rw [he,not_le,← Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)]
    by_cases hi : i < n
    · exact (Image.bit_true hi).trans (ite_eq_left hi).symm
    exact (Image.bit_false hi).trans (ite_eq_right hi).symm
  simp_rw [eq]
  rw [← Finset.sum_filter]
  have h : {i ∈ Finset.range m | i < n} = Finset.range n := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_range]
    omega
  rw [h,Finset.sum_const,Finset.card_range,smul_eq_mul,mul_one]

section Domain

variable (v : Atom.View) (s : List v.G)

theorem order_positive : 0 < v.D.order s := by
  let := Finite.of_injective _ v.faithful
  rw [v.D.order_eq]
  exact Nat.card_pos

theorem order_cap : v.D.order s ≤ 2^(v.n*v.n) := by
  rw [v.D.order_eq]
  have h := card_le_degree_pow v.D.ρ v.D.faithful
  rw [show Nat.card v.X = v.n from Nat.card_eq_fintype_card.trans v.size] at h
  let := Finite.of_injective _ v.faithful
  exact (listGroup s).card_le_card_group.trans h

theorem order_dvd (l : List v.G) (h : listGroup l ≤ listGroup s) :
    v.D.order l ∣ v.D.order s := by
  rw [v.D.order_eq,v.D.order_eq]
  exact Subgroup.card_dvd_of_le h

end Domain

variable {α : Type} {Γ : Context α} (v : α → Atom.View)
    (b s : ∀ a, List (v a).G)

theorem count (hn : Num Γ (fun a => (v a).n)) (h : ∀ a, listGroup (b a) ≤ listGroup (s a))
    (test : Num Γ.bind (fun z => Image.bit ((v z.1).D.order (s z.1) ≤
      2^z.2 * (v z.1).D.order (b z.1)))) :
    Num Γ (fun a => Nat.clog 2 ((v a).D.order (s a) / (v a).D.order (b a))) :=
  (Num.sum' (hn.mul hn) (Image.bit_not test)).congr (fun a =>
    count_tests _ _ _ (order_positive _ _) (order_dvd _ _ _ (h a)) (order_cap _ _))

end GI.Quartic.Large.Linear.Engine.Order
