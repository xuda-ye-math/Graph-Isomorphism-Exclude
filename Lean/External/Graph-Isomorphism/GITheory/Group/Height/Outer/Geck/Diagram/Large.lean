module

public import GITheory.Group.Height.Outer.Geck.Diagram.Characters
public import GITheory.Group.Height.Outer.Geck.Diagram.Chart.Folded
public import GITheory.Group.Height.Outer.Geck.Diagram.Quotient.Height

@[expose] public section

/-!
# The outer height bound for a large field of fixed scalars

The absolute root system is used only through the twisted Cartan
types. The twist may have any period. Its field automorphism only
needs to fix a field of at least nine elements pointwise.
-/

namespace GI.Geck.Bruhat

open RootPairing GI.Height.OuterBudget

variable {ι : Type} {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    {P : RootPairing ι ℤ M N} {b : P.Base} [Fintype ι] [P.IsReduced]
    {K : Type} [Field K] [Finite K] {k : Type*} [Field k] [Finite k]
    {T : Type} [Group T] [Finite T] [Group.IsPerfect T] {e : ℕ}

theorem diagram_card (ht : TwistedType b e) (D : Diagram b) :
    Nat.card (Orb D) ≤ 240 := by
  apply (orb_card_le D).trans
  rcases ht with ⟨h,_⟩|⟨h,_⟩
  · exact (h.card Code.d4).trans (by decide)
  exact (h.card Code.e6).trans (by decide)

theorem folded_large (ht : TwistedType b e) (D : Diagram b) (τ : RingAut K)
    (δ : k →+* K) (hδ : ∀ x, τ (δ x) = δ x) (hk : 8 < Nat.card k)
    (J : Subgroup (D.subgroup τ)) (hJ : commutator (D.subgroup τ) ≤ J)
    (q : J →* T) (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center J) : Low T := by
  obtain ⟨c⟩ := twisted_coloring ht
  let _ := split_group_finite b K
  let _ : Finite (fixedGroup D τ) :=
    Finite.of_injective (Subgroup.inclusion (fixedGroup_le D τ)) (Subgroup.inclusion_injective _)
  let _ : Fact (ringChar K).Prime := ⟨CharP.char_is_prime K _⟩
  let _ : IsMulCommutative (foldedDatum D τ).H := folded_H_abelian D τ c
  let f := (group b K).subtype.comp (D.subgroup τ).subtype
  have hf : Function.Injective f :=
    (group b K).subtype_injective.comp (D.subgroup τ).subtype_injective
  have he : f.range = fixedGroup D τ := by
    unfold f
    rw [MonoidHom.range_comp,(D.subgroup τ).range_subtype,fixedGroup]
  have hs (O : Orb D) : 4 ≤ Nat.card (blockField ht D τ O) :=
    le_trans (by omega : 4 ≤ Nat.card k) (folded_field_card ht D τ δ hδ O)
  let w := foldedWeights ht D τ c
  exact (foldedDatum D τ).low_image (folded_action D τ) (folded_fixed ht D τ)
    (folded_isPGroup D τ (p := ringChar K)) (folded_torus_prime D τ c) (folded_disjoint D τ)
    (folded_opposite ht D τ) w (folded_squares ht D τ c) hs (folded_separated ht D τ δ hδ hk c)
    ((foldedUpperOrder ht D τ).coordinates w) ((foldedLowerOrder ht D τ).coordinates w)
    (diagram_card ht D) (folded_faithful ht D τ c) f hf he J hJ q hq hc

end GI.Geck.Bruhat
