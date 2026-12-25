module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Inner
public import GITheory.Algebra.Finite.Solvable.Conjugation

@[expose] public section

/-!
# Compatible changes of coordinates along the slot permutations

The identity lift is fixed exactly. For a product of group elements
the two candidate lifts induce identical conjugations, hence differ
only by a scalar.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module GI.FiniteAlgebra
open scoped TensorProduct

variable {X G U F : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {V : X → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    (ρ : LinearRight F G U) (π : G →* Equiv.Perm X)
    (f : ∀ i, End F (V i) →ₐ[F] End F U)

private theorem lift_one (i j : X) (h : j = i) :
    ∃ L : V j ≃ₗ[F] V i,
      (∀ A, f i (LinearEquiv.conjAlgEquiv F L A) = ρ.onEnd.act 1 (f j A)) ∧
        ∀ v : ∀ k, V k, L (v j) = v i := by
  subst j
  exact ⟨LinearEquiv.refl F _,fun A => (ρ.onEnd.act_one (f i A)).symm,fun _ => rfl⟩

private theorem compare_lifts (hi : ∀ i, Function.Injective (f i)) (g : G)
    {i j k : X} (h : j = k) (L : V j ≃ₗ[F] V i) (M : V k ≃ₗ[F] V i)
    (hl : ∀ A, f i (LinearEquiv.conjAlgEquiv F L A) = ρ.onEnd.act g (f j A))
    (hm : ∀ A, f i (LinearEquiv.conjAlgEquiv F M A) = ρ.onEnd.act g (f k A)) :
    ∃ c : Fˣ, ∀ v : ∀ x, V x, L (v j) = (c : F) • M (v k) := by
  subst k
  obtain ⟨c,hc⟩ := scalar L M (fun A => hi i ((hl A).trans (hm A).symm))
  exact ⟨c,fun v => hc (v j)⟩

theorem lifts (hi : ∀ i, Function.Injective (f i))
    (hn : ∀ g i, (f (π g i)).range.map
      (LinearEquiv.conjAlgEquiv F (ρ.equiv g)).toAlgHom = (f i).range) :
    ∃ L : ∀ g i, V (π g i) ≃ₗ[F] V i,
      (∀ i (v : ∀ j, V j), L 1 i (v (π 1 i)) = v i) ∧
      (∀ g h i, ∃ c : Fˣ, ∀ v : ∀ j, V j,
        L (g*h) i (v (π (g*h) i)) =
          (c : F) • L h i (L g (π h i) (v (π g (π h i))))) ∧
      ∀ g i A, f i (LinearEquiv.conjAlgEquiv F (L g i) A) =
        ρ.onEnd.act g (f (π g i) A) := by
  have get (g : G) (i : X) : ∃ L : V (π g i) ≃ₗ[F] V i,
      (∀ A, f i (LinearEquiv.conjAlgEquiv F L A) = ρ.onEnd.act g (f (π g i) A)) ∧
      (g = 1 → ∀ v : ∀ j, V j, L (v (π g i)) = v i) := by
    by_cases hg : g = 1
    · subst g
      obtain ⟨L,hL,ho⟩ := lift_one ρ f i (π 1 i) (by rw [map_one]; rfl)
      exact ⟨L,hL,fun _ => ho⟩
    let c := LinearEquiv.conjAlgEquiv F (ρ.equiv g)
    obtain ⟨L,hL⟩ := inner (c.toAlgHom.comp (f (π g i))) (f i)
      (c.injective.comp (hi _)) (hi i) ((AlgHom.range_comp _ _).trans (hn g i))
    exact ⟨L,hL,fun h => (hg h).elim⟩
  choose L hL ho using get
  refine ⟨L,fun i => ho 1 i rfl,?_,hL⟩
  intro g h i
  refine compare_lifts ρ f hi (g*h) (show π (g*h) i = π g (π h i) by rw [map_mul]; rfl)
    (L (g*h) i) ((L g (π h i)).trans (L h i)) (hL _ _) ?_
  intro A
  change f i (LinearEquiv.conjAlgEquiv F (L h i)
    (LinearEquiv.conjAlgEquiv F (L g (π h i)) A)) = _
  rw [hL,hL,ρ.onEnd.act_mul]

end GI.Vector.Coordinates.Decompose
