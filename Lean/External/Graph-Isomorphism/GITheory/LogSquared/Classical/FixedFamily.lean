module

public import GITheory.LogSquared.Classical.Rational
public import GITheory.LogSquared.Classical.Several

@[expose] public section

/-!
# Closing the rational fixed spaces under projective symmetries

Each basis member paid for here may come from a different point.
We use no irreducibility of a tensor power.
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Module Natural Submodule

variable {G I J E V Y : Type*} [Group G] [Group J] [Field E] [AddCommGroup V] [Module E V]
    [AddCommGroup Y] [Module E Y] (ρ : G →* (V ≃ₗ[E] V))

def contra : G →* (Dual E V ≃ₗ[E] Dual E V) where
  toFun g := (ρ g⁻¹).dualMap
  map_one' := by rw [inv_one,map_one]; rfl
  map_mul' g h := by rw [mul_inv_rev,map_mul]; rfl

variable [Fintype I] [Finite J] [FiniteDimensional E V]
    (Q : ProjectiveRight E J (Dual E V)) (μ : G →* J)

theorem fixed_family (hl : Lifts Q μ (contra ρ)) (π : G → I → I)
    (hπ : ∀ g h i, π g i = π h i → π (h⁻¹ * g) i = i)
    (hs : span E {f | ∃ i, f ∈ fixed ρ π i} = ⊤) :
    Nonempty (Family Q (finrank E V * (μ.range.index * Fintype.card I))) := by
  rw [← Subspace.dual_finrank_eq (K := E) (V := V)]
  apply several Q μ (contra ρ) hl _ hs
  rintro f ⟨i,hi⟩
  exact fixed_cover ρ π hi hπ

theorem rational_family [MulAction G I] (hl : Lifts Q μ (contra ρ))
    (R : I → V →ₗ[E] Y) (hi : Function.Injective (LinearMap.pi R))
    (he : ∀ (g : G) i x, R (g • i) (ρ g x) = R i x) :
    Nonempty (Family Q (finrank E V * (μ.range.index * Fintype.card I))) := by
  apply fixed_family ρ Q μ hl (fun g i => g • i) _ (fixed_span ρ _ R hi he)
  intro g h i e
  change g • i = h • i at e
  rw [mul_smul,e,inv_smul_smul]

end GI.LogSquared.Classical.Twist.Data
