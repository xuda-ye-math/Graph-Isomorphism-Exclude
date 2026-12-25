module

public import GITheory.LogSquared.Classical.Separate

@[expose] public section

/-!
# Scalar coordinates from an induced map and a permutation basis

Apply the fourth tensor power before reading any basis positions.
Every scalar coordinate is attached to four labels and one basis
index. In particular, fixing that ordered tuple fixes the functional.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct

variable {I J K V W G : Type*} [Field K] [Group G] [MulAction G I]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (ρ : G →* (V ≃ₗ[K] V)) (σ : G →* (W ≃ₗ[K] W))

theorem coord_permuted (b : Basis J K W) (π : G → Equiv.Perm J)
    (hb : ∀ g j, σ g (b j) = b (π g j)) (g : G) (j : J) (w : W) :
    b.coord (π g j) (σ g w) = b.coord j w := by
  classical
  have e : (b.coord (π g j)).comp (σ g).toLinearMap = b.coord j := by
    apply b.ext
    intro i
    rw [LinearMap.comp_apply,LinearEquiv.coe_coe,hb]
    simp [Finsupp.single_apply]
  exact DFunLike.congr_fun e w

theorem readout (F : I → V →ₗ[K] W) (hf : Function.Injective (LinearMap.pi F))
    (he : ∀ g i x, F (g • i) (ρ g x) = σ g (F i x))
    (b : Basis J K W) (π : G → Equiv.Perm J) (hb : ∀ g j, σ g (b j) = b (π g j)) :
    ∃ R : I × J → Dual K V, Function.Injective (LinearMap.pi R) ∧
      ∀ g i j x, R (g • i,π g j) (ρ g x) = R (i,j) x := by
  refine ⟨fun p => (b.coord p.2).comp (F p.1),?_,?_⟩
  · intro x y h
    apply hf
    funext i
    apply b.repr.injective
    ext j
    exact congrFun h (i,j)
  intro g i j x
  change b.coord (π g j) (F (g • i) (ρ g x)) = b.coord j (F i x)
  rw [he,coord_permuted σ b π hb]

abbrev Twice (X : Type*) := X × X
abbrev Four (X : Type*) := Twice (Twice X)

abbrev Fourth (K V : Type*) [Field K] [AddCommGroup V] [Module K V] :=
  (V ⊗[K] V) ⊗[K] (V ⊗[K] V)

theorem induced_fourth [Fintype I] (i : I) (φ : V →ₗ[K] W)
    (he : ∀ g : G, g • i = i → ∀ x, φ (ρ g x) = σ g (φ x))
    (hs : Simple (fun g => ρ g)) (hn : φ ≠ 0)
    (b : Basis J K (Fourth K W)) (π : G → Equiv.Perm J)
    (hb : ∀ g j, squareAction (squareAction σ) g (b j) = b (π g j)) :
    ∃ R : Four I × J → Dual K (Fourth K V), Function.Injective (LinearMap.pi R) ∧
      ∀ g a j x, R (g • a,π g j) (squareAction (squareAction ρ) g x) = R (a,j) x := by
  have hi := induced_embedding ρ σ i φ he hs hn
  have ht := induce_equivariant ρ σ i φ he
  let F := induce ρ σ i φ
  have hi₂ := square_separates F hi
  have ht₂ := square_equivariant F ρ σ ht
  have hi₄ := square_separates (squareFamily F) hi₂
  have ht₄ := square_equivariant (squareFamily F) (squareAction ρ) (squareAction σ) ht₂
  exact readout (squareAction (squareAction ρ)) (squareAction (squareAction σ))
    (squareFamily (squareFamily F)) hi₄ ht₄ b π hb

end GI.LogSquared.Classical.Twist.Data
