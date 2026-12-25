module

public import GITheory.LogSquared.Classical.FixedLine

@[expose] public section

/-!
# A permutation basis from cancellation of the phase

The equivariant graph produces a fixed vector. Translate it along
the first coordinate to get a basis permuted exactly, with no residual
multipliers. Applying the square argument to the doubled space yields
the fourth power criterion.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct

variable {U Z K V G : Type*} [AddCommGroup U] [AddCommGroup Z] [Field K]
    [AddCommGroup V] [Module K V] [Group G]

noncomputable def squareAction (ρ : G →* (V ≃ₗ[K] V)) :
    G →* (V ⊗[K] V ≃ₗ[K] V ⊗[K] V) where
  toFun g := TensorProduct.congr (ρ g) (ρ g)
  map_one' := by
    rw [map_one]
    apply LinearEquiv.ext
    intro x
    induction x with
    | tmul x y => rw [congr_tmul]; rfl
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  map_mul' g h := by rw [map_mul,TensorProduct.congr_mul]

variable [Fintype U] [FiniteDimensional K V] [Group.IsPerfect G]
    (D : Data U Z K) (A : U → (V ≃ₗ[K] V))
    (π : G → (U ≃+ U)) (ρ : G →* (V ≃ₗ[K] V))

theorem square_basis (ha : D.Acts A) (hd : Fintype.card U = (finrank K V)^2)
    (hr : ∀ g, Implements A (π g) (ρ g)) (e : U ≃+ U) (he : D.Cancels e)
    (hπ : ∀ g z, π g (e z) = e (π g z)) :
    ∃ b : Basis U K (V ⊗[K] V), ∀ g z, squareAction ρ g (b z) = b (π g z) := by
  have dim : Fintype.card U = finrank K (V ⊗[K] V) := by
    rw [Module.finrank_tensorProduct,hd,sq]
  have : Nontrivial (V ⊗[K] V) :=
    finrank_pos_iff.mp (dim ▸ Fintype.card_pos (α := U) : 0 < finrank K (V ⊗[K] V))
  have act := D.pair_acts A ha
  obtain ⟨v,hn,hf⟩ := D.graph_vector (pair A) e act he
  have moved (g : G) : Fixed (pair A) e (squareAction ρ g v) := by
    intro z
    obtain ⟨w,rfl⟩ := (π g).surjective z
    have h := pair_symmetry A (π g) (ρ g) (hr g) (w,e w) v
    rw [hf w] at h
    change pair A (π g w,e (π g w)) _ = _
    rw [← hπ]
    exact h.symm
  have fixed := stable_vector (squareAction ρ) hn
    (fun g => D.fixed_line (pair A) e act dim hn hf (moved g))
  let b := basisOfLinearIndependentOfCardEqFinrank' _
    (D.translate_independent (pair A) e act hn hf) dim
  refine ⟨b,fun g z => ?_⟩
  have h : squareAction ρ g (pair A (z,0) v) =
      pair A (π g z,π g 0) (squareAction ρ g v) :=
    pair_symmetry A (π g) (ρ g) (hr g) (z,0) v
  rw [fixed,map_zero] at h
  simpa only [b,coe_basisOfLinearIndependentOfCardEqFinrank'] using h

theorem fourth_basis (ha : D.Acts A) (hd : Fintype.card U = (finrank K V)^2)
    (hr : ∀ g, Implements A (π g) (ρ g)) (e : (U × U) ≃+ (U × U))
    (he : D.doubled.Cancels e)
    (hπ : ∀ g z, ((π g).prodCongr (π g)) (e z) = e (((π g).prodCongr (π g)) z)) :
    ∃ b : Basis (U × U) K ((V ⊗[K] V) ⊗[K] (V ⊗[K] V)),
      ∀ g z, squareAction (squareAction ρ) g (b z) = b (((π g).prodCongr (π g)) z) := by
  have dim : Fintype.card (U × U) = (finrank K (V ⊗[K] V))^2 := by
    rw [Fintype.card_prod,Module.finrank_tensorProduct,hd,sq,sq]
  exact D.doubled.square_basis (pair A) _ (squareAction ρ) (D.pair_acts A ha) dim
    (fun g => pair_symmetry A _ _ (hr g)) e he hπ

end GI.LogSquared.Classical.Twist.Data
