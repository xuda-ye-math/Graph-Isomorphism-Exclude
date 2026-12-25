module

public import GITheory.Group.Linear.Clifford.Normalizer
public import GITheory.Group.Linear.Clifford.Family
public import GITheory.Group.Semisimple.Permutation
public import GITheory.Group.Semisimple.Alternatives

@[expose] public section

/-!
# Either the product of the outer costs or the full normalizer is small

At most one component can be too large to charge against the size of
the module. If this component has a small automorphism group instead,
the whole primitive linear group has small order.
-/

namespace GI.Linear

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Finite V]

theorem gamma : GammaHat (Nat.card V) (V ≃ₗ[K] V) := by
  let _ := Fintype.ofFinite V
  let ℓ : (V ≃ₗ[K] V) →* Equiv.Perm V := {
    toFun := LinearEquiv.toEquiv
    map_one' := rfl
    map_mul' _ _ := rfl }
  have hi : Function.Injective ℓ := fun _ _ he => LinearEquiv.ext
    (fun x => DFunLike.congr_fun he x)
  exact GammaHat.of_injective ℓ hi (GammaHat.perm (by rw [← Nat.card_eq_fintype_card]))

namespace Family

variable {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)] [∀ i, Group.IsPerfect (G i)]
    [Finite K] {s : Finset ι} {f : ∀ i, G i →* (V ≃ₗ[K] V)} {H : Subgroup (V ≃ₗ[K] V)}
    {a b : ι → ℕ} {c M : ℕ}

theorem Permuted.choice (h : Permuted s f b H) (hp : Primitive H)
    (ha : Active s f) (hc : Commuting s f) (hb : ∀ i, Floor (G i) (b i))
    (hi : ∀ i, Function.Injective (f i)) (hcost : ∀ i, a i ≤ b i^c ∧
      (a i ≤ Nat.card V^c ∨ Nat.card (MulAut (G i)) ≤ M^c)) :
    ∏ i ∈ s, a i ≤ Nat.card V^(c + 2*c) ∨ Nat.card H ≤ Nat.card V * M^c := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨i,his,hmax⟩ := Finset.exists_max_image s b hs
    by_cases hsmall : a i ≤ Nat.card V^c
    · left
      rw [← Finset.mul_prod_erase _ _ his,pow_add]
      refine Nat.mul_le_mul hsmall ((Finset.prod_le_prod
        (s := s.erase i) (g := fun j => b j^c) fun j _ => (hcost j).1).trans ?_)
      rw [Finset.prod_pow,pow_mul]
      exact Nat.pow_le_pow_left (h.product hp ha hc hb his hmax) _
    have hl : Nat.card V < b i := lt_of_not_ge fun hg =>
      hsmall ((hcost i).1.trans (Nat.pow_le_pow_left hg _))
    have hn := h.large hp ha hc hb his hl
    exact Or.inr ((hn.order hp (hi i) (hl.trans_le ((hb i).range _ (ha i his)))).trans
      (Nat.mul_le_mul_left _ ((hcost i).2.resolve_left hsmall)))
  left
  rw [Finset.not_nonempty_iff_eq_empty.mp hs,Finset.prod_empty]
  exact Nat.one_le_pow _ _ Nat.card_pos

end Family
end GI.Linear
