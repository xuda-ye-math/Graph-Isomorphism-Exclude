module

public import GIReduce.LogSquared.Coordinates.AxisImage
public import GIReduce.Vector.Homogeneous.Quartic.Terminal.Chief.Moving.Fixed

@[expose] public section

/-! # Ambient conjugation implements the transport between distinct slots -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.Vector.Coordinates GI.Vector.Coordinates.Join
open GI.FiniteAlgebra Module GI.Vector.Affine.Frame
open scoped TensorProduct
namespace Along

variable {K G U X J : Type} [Field K] [Group G] [AddCommGroup U] [Module K U]
    {ρ : LinearRight K G U} {π : G →* Equiv.Perm X}

section

variable {V : X ⊕ J → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module K (V i)]
    (S : Decompose.System ρ (extend π J) V) (i : X) (g : G)

theorem moving_conj (j : X) (e : π g i = j) (A : End K (V (.inl j))) :
    S.f (.inl i) (((Join.moving S).identify g i j e).symm.conj A) =
      ρ.onEnd.act g (S.f (.inl j) A) := by
  subst j
  exact S.realizes g (.inl i) A

end

variable [Module.Finite K U] [Nontrivial U] {n : X ⊕ J → ℕ}
    (S : Decompose.System ρ (extend π J) (fun i => Fin (n i) → K))

theorem transported (g : G) (i j : X) (e : π g i = j)
    (A : End K (Fin (n (.inl j)) → K)) :
    S.f (.inl i) (((Join.moving (S.change K)).identify g i j e).symm.conj A) =
      ρ.onEnd.act g (S.f (.inl j) A) := by
  subst j
  let a := (TensorProduct.lid K U).symm
  have h (k : X) (z : End K (Fin (n (.inl k)) → K)) (v : U) :
      a (S.f (.inl k) z v) = (S.change K).f (.inl k) z (a v) :=
    Decompose.Diagonal.native_action (S.f (.inl k)) z v
  apply LinearMap.ext
  intro v
  apply a.injective
  rw [h,moving_conj]
  change (ρ.act g).baseChange K
    ((S.change K).f (.inl (π g i)) A ((ρ.act g⁻¹).baseChange K (a v))) =
      a (ρ.act g (S.f (.inl (π g i)) A (ρ.act g⁻¹ v)))
  have e (g : G) (x : U) : (ρ.act g).baseChange K (a x) = a (ρ.act g x) := by
    rw [show a = (TensorProduct.lid K U).symm from rfl,TensorProduct.lid_symm_apply,
      TensorProduct.lid_symm_apply,LinearMap.baseChange_tmul]
  rw [e,← h,e]

end Along

end GI.LogSquared.Coordinates.Native
end
