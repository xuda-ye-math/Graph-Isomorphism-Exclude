module

public import GIReduce.Bound.Ordinary.TopPrincipal.Decompose.Generate
public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Tensor
public import GITheory.Algebra.Finite.Solvable.Conjugation

@[expose] public section

/-!
# Conjugation of the tensor representation

The tensor motion conjugates a coordinate operator to the operator
of the transported slot. Agreement there determines the action
on every endomorphism.
-/

noncomputable section

namespace GI.Vector.Coordinates.Decompose

open Module PiTensorProduct GI.FiniteAlgebra
open scoped TensorProduct

variable {X : Type} [DecidableEq X] [Fintype X] {F : Type} [Field F] {V : X → Type}
    [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)] [∀ i, Module.Finite F (V i)]
variable {G U : Type} [Group G] [AddCommGroup U] [Module F U]
    (ρ : LinearRight F G U) (M : TensorMotion F V G)

omit [Fintype X] [∀ i, Module.Finite F (V i)] in
private theorem move_update (g : G) (i : X) (v : ∀ j, V j) (x : V (M.π g i)) :
    M.move g (Function.update v (M.π g i) x) =
      Function.update (M.move g v) i (M.lift g i x) := by
  funext j
  by_cases hj : j = i
  · subst j
    simp only [TensorMotion.move,Function.update_self]
  simp only [TensorMotion.move,Function.update_of_ne hj,
    Function.update_of_ne ((M.π g).injective.ne hj)]

omit [Fintype X] [∀ i, Module.Finite F (V i)] in
theorem slot_conj (g : G) (i : X) (A : End F (V (M.π g i))) :
    LinearEquiv.conjAlgEquiv F (M.operator g) (slot F V (M.π g i) A) =
      slot F V i (LinearEquiv.conjAlgEquiv F (M.lift g i) A) := by
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := (M.operator g).surjective x
  change M.operator g (slot F V (M.π g i) A ((M.operator g).symm (M.operator g y))) = _
  rw [LinearEquiv.symm_apply_apply]
  induction y using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    rw [map_smul,map_smul,map_smul,map_smul,slot_pure,M.pure,M.pure,slot_pure,move_update]
    have h : LinearEquiv.conjAlgEquiv F (M.lift g i) A (M.move g v i) =
        M.lift g i (A (v (M.π g i))) := by
      change M.lift g i (A ((M.lift g i).symm (M.lift g i (v (M.π g i))))) = _
      rw [LinearEquiv.symm_apply_apply]
    rw [h]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

theorem transport (φ : End F (⨂[F] j, V j) →ₐ[F] End F U)
    (f : ∀ i, End F (V i) →ₐ[F] End F U)
    (hf : ∀ i a, φ (slot F V i a) = f i a)
    (hL : ∀ g i A, f i (LinearEquiv.conjAlgEquiv F (M.lift g i) A) =
        ρ.onEnd.act g (f (M.π g i) A))
    (g : G) (A : End F (⨂[F] j, V j)) :
    φ (LinearEquiv.conjAlgEquiv F (M.operator g) A) = ρ.onEnd.act g (φ A) := by
  let a := φ.comp (LinearEquiv.conjAlgEquiv F (M.operator g)).toAlgHom
  let b := (LinearEquiv.conjAlgEquiv F (ρ.equiv g)).toAlgHom.comp φ
  have he : a = b := by
    apply AlgHom.equalizer_eq_top.mp
    apply generate
    intro j B
    obtain ⟨i,rfl⟩ := (M.π g).surjective j
    change φ (LinearEquiv.conjAlgEquiv F (M.operator g) (slot F V (M.π g i) B)) =
      ρ.onEnd.act g (φ (slot F V (M.π g i) B))
    rw [slot_conj,hf,hf,hL]
  exact DFunLike.congr_fun he A

end GI.Vector.Coordinates.Decompose
