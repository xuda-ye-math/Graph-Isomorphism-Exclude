module

public import GITheory.Abelian.Letters.Products
public import GITheory.Abelian.Letters.Binomial

@[expose] public section

/-!
# Counting reserved letters and their labels
-/

namespace GI.Abelian.Letters

open Equiv

variable {I : Type*} [DecidableEq I] (m : I → ℕ) (s : Finset (Positions (sizes m)))

def selected (i : I) :=
  ((fiber s i) ×ˢ (Finset.univ : Finset (Fin 6))).map (packing (m i))

def reserve (i : I) :=
  if (fiber s i).card = sizes m i then Finset.univ else selected m s i

theorem mem_selected (i : I) (j : Fin (sizes m i)) (x : Fin 6) :
    block j x ∈ selected m s i ↔ j ∈ fiber s i := by
  change packing (m i) (j,x) ∈ _ ↔ _
  simp [selected]

theorem selected_card (i : I) : (selected m s i).card = 6 * (fiber s i).card := by
  rw [selected,Finset.card_map,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.mul_comm]

theorem fiber_le (i : I) : (fiber s i).card ≤ sizes m i := by
  simpa only [Fintype.card_fin] using (fiber s i).card_le_univ

theorem reserve_card (i : I) (h : 6 ≤ m i) : (reserve m s i).card ≤ 11*(fiber s i).card := by
  unfold reserve
  split
  · rename_i he
    rw [Finset.card_univ,Fintype.card_fin,he,sizes]
    omega
  · rw [selected_card]
    omega

theorem reserve_labels (i : I) :
    (m i).choose (reserve m s i).card ≤ ((sizes m i).choose (fiber s i).card *
      2^(fiber s i).card)^72 := by
  unfold reserve
  split
  · rename_i he
    rw [Finset.card_univ,Fintype.card_fin,he,Nat.choose_self,Nat.choose_self,one_mul]
    exact Nat.one_le_pow _ _ (by positivity)
  · rw [selected_card]
    exact choose_letters (fiber_le m s i)

variable [Fintype I]

theorem reserve_total (h : ∀ i, 6 ≤ m i) : ∑ i, (reserve m s i).card ≤ 11*s.card := by
  simpa only [← Finset.mul_sum,card_fiber] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => reserve_card m s i (h i))

theorem labels_bound :
    (∏ i, (m i).choose (reserve m s i).card) ≤
      ((∏ i, (sizes m i).choose (fiber s i).card) * 2^s.card)^72 := by
  simpa only [Finset.prod_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,card_fiber] using
    Finset.prod_le_prod (s := Finset.univ) (fun i _ => reserve_labels m s i)

end GI.Abelian.Letters
