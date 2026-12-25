module

public import GITheory.Group.Geck.Twist

@[expose] public section

/-!
# Degree estimates for fixed subgroups of the diagram-field twist

Only one long simple root fixed by the diagram is required. The
field estimate uses the subfield fixed by the coefficient map.
-/

noncomputable section
noncomputable section
namespace GI.Geck

open RootPairing
variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N}
  {b : P.Base}

namespace Diagram
variable (D : Diagram b) {E : Type*} [Field E] (τ : E ≃+* E)
  [Fintype ι] [P.IsReduced] [Finite E]
universe u v
variable {T : Type u} [Group T] {F : Type v} [Field F] (δ : F →+* E)
  (hτ : ∀ a, τ (δ a) = δ a) {i : b.support} (hi : Long P i) (hd : D.base i = i)

abbrev subgroup := Chevalley.fixed (D.twist τ)

include hi hd hτ in
theorem fixed_power (p : D.subgroup τ →* T)
    (hk : p.ker ≤ Subgroup.center (D.subgroup τ)) : PowerScalars T F 2 := by
  have hs : Chevalley.Diagram (D.twist τ) (D.subgroup τ) := Or.inl fun _ hm => hm
  apply Chevalley.fixed_power (Geck.cartan i E) δ (transport hi E) (transport_injective hi E)
    _ _ hs p hk
  · intro a
    rw [transport_upper]
    refine ⟨⟨_,positive_mem i (δ a)⟩,?_,rfl⟩
    apply (Chevalley.fixed_iff (D.twist τ) _).mpr
    rw [D.twist_positive,hd,hτ]
  · intro a
    rw [transport_lower]
    refine ⟨⟨_,negative_mem i (δ a)⟩,?_,rfl⟩
    apply (Chevalley.fixed_iff (D.twist τ) _).mpr
    rw [D.twist_negative,hd,hτ]

variable [Finite F] {e : ℕ}

include hi hd hτ in
theorem fixed_bound (he : Nat.card E ≤ Nat.card F ^ e) (p : D.subgroup τ →* T)
    (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center (D.subgroup τ)) :
    Simple.BoundedRoot.{u,v} T (e*(b.support.card + Nat.card ι)^2) := by
  apply Simple.BoundedRoot.of_field (D.fixed_power τ δ hτ hi hd p hk)
  exact Chevalley.order_of_cover ((group b E).subtype.comp (D.subgroup τ).subtype)
    ((group b E).subtype_injective.comp (D.subgroup τ).subtype_injective)
    p hp (dimension b E).le he

include hi hd hτ in
theorem fixed_degree [Finite T] [Nontrivial T] {d : ℕ}
    (he : Nat.card E ≤ Nat.card F ^ e) (p : D.subgroup τ →* T)
    (hp : Function.Surjective p) (hk : p.ker ≤ Subgroup.center (D.subgroup τ))
    (ha : EmbedsSym d T) : Nat.card F ≤ 2*d ∧
    Nat.card T ≤ d^(2*(e*(b.support.card + Nat.card ι)^2)) :=
  ⟨ha.field_size (D.fixed_power τ δ hτ hi hd p hk) (by decide),
    (D.fixed_bound τ δ hτ hi hd he p hp hk).order ha⟩

end Diagram
end GI.Geck
end
