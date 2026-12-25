module

public import GITheory.LogSquared.Classical.Rotation

@[expose] public section

/-!
# A uniform fourth-power permutation theorem

Only the additive exponent of the parameter group is used to construct
the change of indices. This works in every defining characteristic and
requires no scalar extension for the parameter group.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct

variable {U Z K V G : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] [Group G] [Fintype U] [FiniteDimensional K V]
    [Group.IsPerfect G] (D : Data U Z K) (A : U → (V ≃ₗ[K] V))
    (π : G → (U ≃+ U)) (ρ : G →* (V ≃ₗ[K] V))

theorem permutation_fourth (ha : D.Acts A) (hd : Fintype.card U = (finrank K V)^2)
    (hr : ∀ g, Implements A (π g) (ρ g)) (p : ℕ) [Fact p.Prime]
    (hp : ∀ x : U, p • x = 0) :
    ∃ b : Basis (U × U) K ((V ⊗[K] V) ⊗[K] (V ⊗[K] V)),
      ∀ g u v, squareAction (squareAction ρ) g (b (u,v)) = b (π g u,π g v) := by
  obtain ⟨a,b,h⟩ := coefficients p hp
  obtain ⟨basis,hb⟩ := D.fourth_basis A π ρ ha hd hr (rotation a b h)
    (rotation_cancels a b h D) (fun g => rotation_commutes a b h (π g))
  exact ⟨basis,fun g u v => hb g (u,v)⟩

theorem permutation_second (ha : D.Acts A) (hd : Fintype.card U = (finrank K V)^2)
    (hr : ∀ g, Implements A (π g) (ρ g)) (hp : ∀ x : U, (2 : ℕ) • x = 0) :
    ∃ b : Basis U K (V ⊗[K] V), ∀ g z, squareAction ρ g (b z) = b (π g z) := by
  apply D.square_basis A π ρ ha hd hr (AddEquiv.refl U) _ (fun _ _ => rfl)
  intro z w
  change D.phase z w * D.phase z w = 1
  rw [← D.phase_left,← two_smul ℕ,hp]
  simp [phase]

end GI.LogSquared.Classical.Twist.Data
