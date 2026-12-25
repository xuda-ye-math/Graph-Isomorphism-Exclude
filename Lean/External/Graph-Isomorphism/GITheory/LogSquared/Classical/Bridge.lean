module

public import GITheory.LogSquared.Classical.Factors
public import GITheory.LogSquared.Classical.FixedFamily

@[expose] public section

/-!
# From a stabilizer map to rational projective lines

The algebraically closed field enters only in the separating family.
The rational search uses the action on the original tensor power.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module GI.FiniteAlgebra Natural

variable {K G I V W U Z : Type*} [Field K] [Group G] [Group.IsPerfect G]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [AddCommGroup Z] [Fintype U] [MulAction G U]
    [Fintype I] [MulAction G I] [FiniteDimensional K W]
    {p : ℕ} [Fact p.Prime] (ρ : G →* (V ≃ₗ[K] V)) (σ : G →* (W ≃ₗ[K] W))

theorem Factors.coordinates (F : Factors U Z p σ) (i : I) (φ : V →ₗ[K] W)
    (he : ∀ g : G, g • i = i → ∀ x, φ (ρ g x) = σ g (φ x))
    (hs : Simple (fun g => ρ g)) (hn : φ ≠ 0) :
    ∃ R : Four I × Twice U → Dual K (Fourth K V), Function.Injective (LinearMap.pi R) ∧
      ∀ (g : G) j x, R (g • j) (squareAction (squareAction ρ) g x) = R j x := by
  obtain ⟨b,hb⟩ := F.permuted σ
  obtain ⟨R,hi,hr⟩ := induced_fourth ρ σ i φ he hs hn b (fun g : G => MulAction.toPerm g) hb
  exact ⟨R,hi,fun g j => hr g j.1 j.2⟩

variable {E X J : Type*} [Field E] [Algebra E K] [AddCommGroup X] [Module E X]
    [FiniteDimensional E X] [Group J] [Finite J]

theorem Factors.rational_span (F : Factors U Z p σ) (i : I) (φ : V →ₗ[K] W)
    (he : ∀ g : G, g • i = i → ∀ x, φ (ρ g x) = σ g (φ x))
    (hs : Simple (fun g => ρ g)) (hn : φ ≠ 0)
    (τ : G →* (X ≃ₗ[E] X))
    (j : X →ₛₗ[algebraMap E K] Fourth K V) (hj : Function.Injective j)
    (ht : ∀ g x, j (τ g x) = squareAction (squareAction ρ) g (j x)) :
    Submodule.span E {f | ∃ a : Four I × Twice U,
      f ∈ fixed τ (fun g j => g • j) a} = ⊤ := by
  obtain ⟨R,hi,hr⟩ := F.coordinates ρ σ i φ he hs hn
  let r (a : Four I × Twice U) : X →ₗ[E] K :=
    { toFun := fun x => R a (j x)
      map_add' := fun x y => by rw [map_add,map_add]
      map_smul' := fun c x => by rw [map_smulₛₗ,map_smul,RingHom.id_apply,Algebra.smul_def (R := E)]; rfl }
  apply fixed_span τ _ r
  · intro x y h
    apply hj
    apply hi
    funext a
    exact congrFun h a
  intro g a x
  change R (g • a) (j (τ g x)) = R a (j x)
  rw [ht,hr]

theorem Factors.rational (F : Factors U Z p σ) (i : I) (φ : V →ₗ[K] W)
    (he : ∀ g : G, g • i = i → ∀ x, φ (ρ g x) = σ g (φ x))
    (hs : Simple (fun g => ρ g)) (hn : φ ≠ 0)
    (τ : G →* (X ≃ₗ[E] X)) (Q : ProjectiveRight E J (Dual E X)) (μ : G →* J)
    (hl : Lifts Q μ (contra τ))
    (j : X →ₛₗ[algebraMap E K] Fourth K V) (hj : Function.Injective j)
    (ht : ∀ g x, j (τ g x) = squareAction (squareAction ρ) g (j x)) :
    Nonempty (Family Q (finrank E X * (μ.range.index *
      Fintype.card (Four I × Twice U)))) := by
  apply fixed_family τ Q μ hl _ _ (F.rational_span ρ σ i φ he hs hn τ j hj ht)
  intro g h a e
  change g • a = h • a at e
  rw [mul_smul,e,inv_smul_smul]

end GI.LogSquared.Classical.Twist.Data
