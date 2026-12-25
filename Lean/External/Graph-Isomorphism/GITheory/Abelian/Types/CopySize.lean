module

public import GITheory.Abelian.Types.LocalPoints

@[expose] public section

/-!
# Sizes of the copied local domains

The size of one copied part is the sum of the old sizes over the
supporters of that type. Weighting by the simple dimension recovers
the original layer budget, even if many copied parts overlap in origin.
-/

namespace GI.Abelian.Types.Layer

open GI.FiniteAlgebra GI.Vector.Affine Module GI.FiniteAlgebra.Solvable

variable {F G V M I X : Type*} [Field F] [Group G]
    [AddCommGroup V] [Module F V] [AddCommGroup M] [Module F M]
    {ρ : LinearRight F G V} {σ : LinearRight F G M} {H : Subgroup G}
    (L : Layer σ ρ H I)

namespace LocalPoints

variable {L} (D : L.LocalPoints X) [Finite V]

abbrev Old (i : I) := {x // D.owner x = i}

def unfoldSite (a : Index ρ H) : D.Site a ≃ (Σ i : L.Support a, D.Old i.val) where
  toFun x := ⟨⟨_,x.property⟩,⟨x.val,rfl⟩⟩
  invFun i := ⟨i.2.val,by rw [i.2.property]; exact i.1.property⟩
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨i,hi⟩,⟨x,hx⟩⟩
    change D.owner x = i at hx
    subst i
    rfl

variable [Finite X]

instance finite_site (a : Index ρ H) : Finite (D.Site a) := by
  unfold Site
  infer_instance

instance finite_carrier : Finite D.Carrier := by
  have := finite_index ρ H
  unfold Carrier
  infer_instance

theorem site_bound [Finite I] (a : Index ρ H) (s : ℕ)
    (h : ∀ i, Nat.card (D.Old i) ≤ s) :
    Nat.card (D.Site a) ≤ Nat.card (L.Support a) * s := by
  classical
  let _ := Fintype.ofFinite (L.Support a)
  rw [Nat.card_congr (D.unfoldSite a),Nat.card_sigma,Nat.card_eq_fintype_card,
    ← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  exact Finset.sum_le_sum fun i _ => h i.val

variable [H.Normal] [Fintype I] [Finite M]

omit [Fintype I] [Finite M] in
theorem width (h : ρ.Simple) [Finite I] (a : Index ρ H) (s : ℕ)
    (hsize : ∀ i, Nat.card (D.Old i) ≤ s) :
    Nat.card D.Carrier ≤ Nat.card (Index ρ H) * (Nat.card (L.Support a) * s) := by
  classical
  have := finite_index ρ H
  let _ := Fintype.ofFinite (Index ρ H)
  rw [Carrier,Nat.card_sigma,Nat.card_eq_fintype_card,
    ← Finset.card_univ,← smul_eq_mul,← Finset.sum_const]
  apply Finset.sum_le_sum
  intro b _
  rw [L.support_card h a b]
  exact D.site_bound b s hsize

theorem weighted_width (h : ρ.Simple) (a : Index ρ H) (s w : ℕ)
    (hsize : ∀ i, Nat.card (D.Old i) ≤ s) :
    Nat.card D.Carrier * degree a * w ≤ (∑ i, finrank F (L.piece i) * w) * s := by
  refine le_trans (Nat.mul_le_mul_right w (Nat.mul_le_mul_right (degree a)
    (D.width h a s hsize))) ?_
  refine le_trans (le_of_eq ?_) (Nat.mul_le_mul_right s (L.weighted h a w))
  ac_rfl

end LocalPoints

end GI.Abelian.Types.Layer
