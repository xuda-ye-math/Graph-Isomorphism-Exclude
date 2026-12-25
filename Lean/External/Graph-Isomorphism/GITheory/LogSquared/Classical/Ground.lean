module

public import GITheory.LogSquared.Classical.Extension
public import GITheory.LogSquared.Classical.Bridge

@[expose] public section

/-!
# Fourth-power families for a representation over the original field

The extension and its action are constructed here. There is no
additional hypothesis about an embedding of the two tensor powers.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct GI.FiniteAlgebra Natural

variable {G E X : Type*} [Group G] [Field E] [AddCommGroup X] [Module E X]
    (K : Type*) [Field K] [Algebra E K] (τ : G →* (X ≃ₗ[E] X))

noncomputable def extendAction : G →* (K ⊗[E] X ≃ₗ[K] K ⊗[E] X) where
  toFun g := (τ g).baseChange E K X X
  map_one' := by rw [map_one,LinearEquiv.baseChange_one]
  map_mul' g h := by rw [map_mul,LinearEquiv.baseChange_mul]

theorem extend_square {V ι : Type*} [AddCommGroup V] [Module K V]
    (ρ : G →* (V ≃ₗ[K] V)) (f : X →ₛₗ[algebraMap E K] V)
    (b : Basis ι E X) (c : Basis ι K V) (hb : BasisExtension f b c)
    (h : ∀ g x, f (τ g x) = ρ g (f x)) :
    ∃ j : X ⊗[E] X →ₛₗ[algebraMap E K] V ⊗[K] V, Function.Injective j ∧
      ∀ g x, j (squareAction τ g x) = squareAction ρ g (j x) := by
  have h₂ := BasisExtension.square f hb
  exact ⟨TensorProduct.map f f,BasisExtension.injective (b := b.tensorProduct b)
    (c := c.tensorProduct c) _ h₂,square_natural f τ ρ h⟩

theorem extend_fourth :
    ∃ j : Fourth E X →ₛₗ[algebraMap E K] Fourth K (K ⊗[E] X), Function.Injective j ∧
      ∀ g x, j (squareAction (squareAction τ) g x) =
        squareAction (squareAction (extendAction K τ)) g (j x) := by
  let f := extendVector (X := X) (E := E) K
  have h : ∀ g x, f (τ g x) = extendAction K τ g (f x) := fun _ _ => rfl
  let b := Module.Free.chooseBasis E X
  let c := b.baseChange K
  have hb := extend_vector K b
  have h₂ := BasisExtension.square f hb
  let f₂ : X ⊗[E] X →ₛₗ[algebraMap E K] (K ⊗[E] X) ⊗[K] (K ⊗[E] X) := TensorProduct.map f f
  exact extend_square K (squareAction τ) (squareAction (extendAction K τ)) f₂
    (b.tensorProduct b) (c.tensorProduct c) h₂ (square_natural f τ (extendAction K τ) h)

theorem fourth_rank [FiniteDimensional E X] : finrank E (Fourth E X) = (finrank E X)^4 := by
  unfold Fourth
  rw [Module.finrank_tensorProduct,Module.finrank_tensorProduct]
  ring

variable {K} {J W U Z I : Type*} [Group J] [Finite J] [Group.IsPerfect G]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] [FiniteDimensional E X]
    [AddCommGroup U] [AddCommGroup Z] [Fintype U] [MulAction G U]
    [Fintype I] [MulAction G I] {p : ℕ} [Fact p.Prime] (σ : G →* (W ≃ₗ[K] W))

theorem Factors.ground_span (F : Factors U Z p σ) (i : I) (φ : K ⊗[E] X →ₗ[K] W)
    (he : ∀ g : G, g • i = i → ∀ x, φ (extendAction K τ g x) = σ g (φ x))
    (hs : Simple (fun g => extendAction K τ g)) (hn : φ ≠ 0)
    : Submodule.span E {f | ∃ a : Four I × Twice U,
      f ∈ fixed (squareAction (squareAction τ)) (fun g j => g • j) a} = ⊤ := by
  obtain ⟨j,hj,ht⟩ := extend_fourth K τ
  exact F.rational_span (extendAction K τ) σ i φ he hs hn _ j hj ht

theorem Factors.ground (F : Factors U Z p σ) (i : I) (φ : K ⊗[E] X →ₗ[K] W)
    (he : ∀ g : G, g • i = i → ∀ x, φ (extendAction K τ g x) = σ g (φ x))
    (hs : Simple (fun g => extendAction K τ g)) (hn : φ ≠ 0)
    (Q : ProjectiveRight E J (Dual E (Fourth E X))) (μ : G →* J)
    (hl : Lifts Q μ (contra (squareAction (squareAction τ)))) :
    Nonempty (Family Q ((finrank E X)^4 * (μ.range.index *
      Fintype.card (Four I × Twice U)))) := by
  obtain ⟨j,hj,ht⟩ := extend_fourth K τ
  rw [← fourth_rank]
  exact F.rational (extendAction K τ) σ i φ he hs hn _ Q μ hl j hj ht

end GI.LogSquared.Classical.Twist.Data
