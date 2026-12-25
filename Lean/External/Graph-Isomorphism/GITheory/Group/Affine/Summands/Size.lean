module

public import GITheory.Group.Linear.Orbit.Coordinates

@[expose] public section

/-!
# Size of the set of tagged summand vectors

Each summand has at least two elements. Their disjoint union is
therefore no larger than their product, and the number of summands
is at most the binary logarithm of the product.
-/

namespace GI.Linear.Blocks

theorem sum_le_product {ι : Type*} (s : Finset ι) (f : ι → ℕ) (hf : ∀ i, 2 ≤ f i) :
    ∑ i ∈ s, f i ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.prod_insert hi]
    by_cases h : s.Nonempty
    · obtain ⟨j,hj⟩ := h
      have hp : 2 ≤ ∏ j ∈ s, f j := (hf j).trans
        (Finset.single_le_prod (fun a _ => le_trans (by decide) (hf a)) hj)
      apply (Nat.add_le_add_left ih _).trans
      have h₁ := Nat.mul_le_mul_right (∏ j ∈ s, f j) (hf i)
      have h₂ := Nat.mul_le_mul_left (f i) hp
      omega
    simp [Finset.not_nonempty_iff_eq_empty.mp h]

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]
    {H : Subgroup (V ≃ₗ[K] V)} {t : ℕ} (B : Blocks H t)

abbrev Tagged := Σ i, B.space i

theorem two (i : Fin t) : 2 ≤ Nat.card (B.space i) := by
  have := B.nontrivial i
  exact Finite.one_lt_card

theorem degree : Nat.card B.Tagged ≤ Nat.card V := by
  rw [Tagged,Nat.card_sigma,B.card]
  exact sum_le_product _ _ B.two

include B in
theorem clusters : t ≤ Nat.clog 2 (Nat.card V) := by
  refine le_trans (Nat.le_log_of_pow_le (by decide : 1 < 2) ?_) (Nat.log_le_clog _ _)
  rw [B.card]
  simpa using (Finset.prod_le_prod (s := Finset.univ) (f := fun _ => 2)
    (fun i _ => B.two i))

omit [Finite V] in
theorem tagged_ext {x y : B.Tagged} (hi : x.fst = y.fst) (hv : x.snd.val = y.snd.val) :
    x = y := by
  obtain ⟨i,x⟩ := x
  obtain ⟨j,y⟩ := y
  change i = j at hi
  subst j
  exact congrArg (Sigma.mk i) (Subtype.ext hv)

end GI.Linear.Blocks
