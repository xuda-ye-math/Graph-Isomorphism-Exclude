module

public import GITheory.Abelian.Heavy.Normalizer.Permutations
public import GITheory.Abelian.Heavy.Normalizer.Residual
public import GITheory.Group.Height.Outer.Order.Basic
public import GITheory.Group.Linear.Family.Cost

@[expose] public section

/-!
# Residual of a primitive group with no exceptional coordinate

If all simple coordinates have order at most the number of vectors,
the product of their orders is at most its cube. The outer costs
multiply over the family of commuting lifts.
-/

namespace GI.Abelian.Heavy.Normalizer

open GI.RadicalFree GI.Linear

variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {H : Subgroup (V ≃ₗ[F] V)} {c : ℕ}

theorem components_order {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)]
    [∀ i, Group.IsPerfect (G i)] {f : ∀ i, G i →* (V ≃ₗ[F] V)} {b : ι → ℕ}
    (hp : Linear.Primitive H) (hm : Family.Permuted Finset.univ f b H)
    (ha : Family.Active Finset.univ f) (hc : Family.Commuting Finset.univ f)
    (hb : ∀ i, Family.Floor (G i) (b i)) (hs : ∀ i, b i ≤ Nat.card V) :
    ∏ i, b i ≤ Nat.card V^3 := by
  classical
  rcases (Finset.univ : Finset ι).eq_empty_or_nonempty with he|hne
  · rw [he,Finset.prod_empty]
    exact Nat.one_le_pow _ _ Nat.card_pos
  obtain ⟨i,hi,hmax⟩ := Finset.univ.exists_max_image b hne
  rw [← Finset.mul_prod_erase _ _ hi,pow_succ']
  exact Nat.mul_le_mul (hs i) (hm.product hp ha hc hb hi hmax)

theorem outer_rate {C Q T : Type} [Group C] [Group Q] [Group T]
    [Finite T] [IsSimpleGroup T] [Group.IsPerfect T] {p : C →* Q} {f : T →* Q}
    (bound : Simple.OuterOrder.{0} c) (D : Lift p f) (q : ℕ) :
    Family.Rate D.L q c (Nat.card (Simple.Outer T)) := by
  intro N hn hne m hg _
  have hk := (hn.map D.proj D.onto).eq_bot_or_eq_top.resolve_right
    (fun ht => hne (D.minimal N ht))
  have ho := QuotientGroup.lift_surjective_of_surjective N D.proj D.onto
    ((N.map_eq_bot_iff).mp hk)
  rw [pow_mul]
  exact bound T _ (GammaHat.of_surjective _ ho hg).simple

theorem small_residual {C Q : Type} [Group C] [Group Q] [Finite C] [Finite Q] [Fintype (minima Q)]
    {p : C →* Q} (bound : Simple.OuterOrder.{0} c) (hr : RadicalFree Q)
    (P : ∀ M : minima Q, Power M) (D : ∀ i, Lift p (component P i))
    {f : ∀ i, (D i).L →* (V ≃ₗ[F] V)} (hp : Linear.Primitive H)
    (hm : Family.Permuted Finset.univ f (fun i => Nat.card (simpleType P i)) H)
    (ha : Family.Active Finset.univ f) (hc : Family.Commuting Finset.univ f)
    (hs : ∀ i, Nat.card (simpleType P i) ≤ Nat.card V) :
    Nat.card Q ≤ Nat.card V^(5+2*c) := by
  have ho := Family.product_card (fun i => outer_rate bound (D i) (Nat.card F))
    V Finset.univ f ha hc
  have ht := components_order hp hm ha hc (fun i => (D i).order) hs
  apply (residual_order hr P).trans
  simp_rw [automorphism_order]
  rw [Finset.prod_mul_distrib,show 5+2*c = (2*c+3)+2 by omega,pow_add,pow_add]
  exact Nat.mul_le_mul (Nat.mul_le_mul ho ht) (permutations hm hp ha hc)

end GI.Abelian.Heavy.Normalizer
