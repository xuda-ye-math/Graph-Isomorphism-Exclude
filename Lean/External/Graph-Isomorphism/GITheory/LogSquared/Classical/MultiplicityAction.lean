module

public import GITheory.LogSquared.Classical.Multiplicity

@[expose] public section

/-!
# The genuine action on the multiplicity space

Act on a map by the given target action and the inverse implementing
action on the source. Their permutations of the indices agree, so
every translate of an intertwiner is again an intertwiner.
-/

namespace GI.LogSquared.Classical.Twist.Data
open Module TensorProduct

variable {U K V W G : Type*} [AddCommGroup U] [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W] [Group G]
    (A : U → (V ≃ₗ[K] V)) (B : U → (W ≃ₗ[K] W))
    (ρ : G →* (V ≃ₗ[K] V)) (σ : G →* (W ≃ₗ[K] W))
    (π : G → (U ≃+ U)) (hr : ∀ g, Implements A (π g) (ρ g))
    (hs : ∀ g, Implements B (π g) (σ g))

include hr hs

theorem on_copies (g : G) (T : V →ₗ[K] W) (ht : T ∈ copies A B) :
    (ρ g).arrowCongr (σ g) T ∈ copies A B := by
  intro w x
  obtain ⟨z,rfl⟩ := (π g).surjective w
  obtain ⟨y,rfl⟩ := (ρ g).surjective x
  simp only [LinearEquiv.arrowCongr_apply,← hr g z,LinearEquiv.symm_apply_apply,ht z,hs g z]

theorem copies_map (g : G) :
    (copies A B).map ((ρ g).arrowCongr (σ g)).toLinearMap = copies A B := by
  apply le_antisymm
  · rintro _ ⟨T,ht,rfl⟩
    exact on_copies A B ρ σ π hr hs g T ht
  intro T ht
  refine ⟨_,on_copies A B ρ σ π hr hs g⁻¹ T ht,?_⟩
  simp only [map_inv,LinearEquiv.coe_coe]
  exact ((ρ g).arrowCongr (σ g)).apply_symm_apply T

noncomputable def multiplicityAction : G →* ((copies A B) ≃ₗ[K] (copies A B)) where
  toFun g := ((ρ g).arrowCongr (σ g)).ofSubmodules _ _ (copies_map A B ρ σ π hr hs g)
  map_one' := by
    apply LinearEquiv.ext
    intro T
    apply Subtype.ext
    change (ρ 1).arrowCongr (σ 1) T.val = T.val
    rw [map_one,map_one]
    rfl
  map_mul' g h := by
    apply LinearEquiv.ext
    intro T
    apply Subtype.ext
    change (ρ (g*h)).arrowCongr (σ (g*h)) T.val =
      (ρ g).arrowCongr (σ g) ((ρ h).arrowCongr (σ h) T.val)
    rw [map_mul,map_mul]
    rfl

theorem evaluation_equivariant (g : G) (u : V ⊗[K] (copies A B)) :
    evaluate A B (TensorProduct.congr (ρ g) (multiplicityAction A B ρ σ π hr hs g) u) =
      σ g (evaluate A B u) := by
  induction u with
  | tmul x T =>
    rw [TensorProduct.congr_tmul,evaluate_pure,evaluate_pure]
    change (ρ g).arrowCongr (σ g) T.val (ρ g x) = σ g (T.val x)
    rw [LinearEquiv.arrowCongr_apply,LinearEquiv.symm_apply_apply]
  | add u v hu hv => rw [map_add,map_add,map_add,map_add,hu,hv]

end GI.LogSquared.Classical.Twist.Data
