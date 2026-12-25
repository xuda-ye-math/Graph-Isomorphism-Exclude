module

public import GITheory.Algebra.Finite.Projective
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic

@[expose] public section

/-!
# Tensor permutations with projective maps between the factors

Right actions on pure tensors read the old entry at the outer
permutation of the destination. The product of the local discrepancies
is a single field unit, including the empty product.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.FiniteAlgebra PiTensorProduct
open scoped TensorProduct

variable (F : Type) [Field F] {X : Type} (V : X → Type)
    [∀ x, AddCommGroup (V x)] [∀ x, Module F (V x)]

def permute (π : Equiv.Perm X) (f : ∀ x, V (π x) ≃ₗ[F] V x) :
    (⨂[F] x, V x) ≃ₗ[F] (⨂[F] x, V x) :=
  (reindex F V π.symm).trans (PiTensorProduct.congr f)

theorem permute_tprod (π : Equiv.Perm X) (f : ∀ x, V (π x) ≃ₗ[F] V x)
    (v : ∀ x, V x) :
    permute F V π f (tprod F v) = tprod F (fun x => f x (v (π x))) := by
  rw [permute,LinearEquiv.trans_apply,reindex_tprod,congr_tprod]
  rfl

/-- State composition on sections of the family. This avoids identifying
different spaces by an arbitrary basis change when the source index moves. -/
structure TensorMotion (H : Type) [Group H] where
  π : H →* Equiv.Perm X
  lift : ∀ (g : H) (x : X), V (π g x) ≃ₗ[F] V x
  one : ∀ x (v : ∀ j, V j), lift 1 x (v (π 1 x)) = v x
  mul : ∀ g h x, ∃ c : Fˣ, ∀ v : ∀ j, V j,
    lift (g*h) x (v (π (g*h) x)) =
      (c : F) • lift h x (lift g (π h x) (v (π g (π h x))))

namespace TensorMotion

variable {F V} {H : Type} [Group H] (M : TensorMotion F V H)

def move (g : H) (v : ∀ j, V j) (x : X) : V x :=
  M.lift g x (v (M.π g x))

def operator (g : H) := permute F V (M.π g) (M.lift g)

theorem pure (g : H) (v : ∀ j, V j) :
    M.operator g (tprod F v) = tprod F (M.move g v) :=
  permute_tprod F V _ _ _

theorem operator_one (z : ⨂[F] x, V x) : M.operator 1 z = z := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a v => rw [map_smul,M.pure,show M.move 1 v = v from funext fun j => M.one j v]
  | add x y hx hy => rw [map_add,hx,hy]

variable [Fintype X]

theorem operator_mul (g h : H) :
    ∃ c : Fˣ, ∀ z, M.operator (g*h) z = (c : F) • M.operator h (M.operator g z) := by
  choose c hc using M.mul g h
  refine ⟨∏ x, c x,fun z => ?_⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    have e : M.move (g*h) v = fun x => (c x : F) • M.move h (M.move g v) x :=
      funext fun x => hc x v
    rw [map_smul,map_smul,map_smul,M.pure,M.pure,M.pure,e,
      MultilinearMap.map_smul_univ,Units.coe_prod,smul_comm]
    simp only [RingHom.id_apply]
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,smul_add]

def projective : ProjectiveRight F H (⨂[F] x, V x) where
  act := M.operator
  act_mul := M.operator_mul

/-- Compare two choices of local lifts without assuming the factors
or their product have positive dimension. -/
theorem rescale (g : H) (f : ∀ x, V (M.π g x) ≃ₗ[F] V x)
    (hf : ∀ x, ∃ c : Fˣ, ∀ z, f x z = (c : F) • M.lift g x z) :
    ∃ c : Fˣ, ∀ z, permute F V (M.π g) f z = (c : F) • M.operator g z := by
  choose c hc using hf
  refine ⟨∏ x, c x,fun z => ?_⟩
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    have he : (fun x => f x (v (M.π g x))) = fun x => (c x : F) • M.move g v x :=
      funext fun x => hc x _
    rw [map_smul,map_smul,permute_tprod,M.pure,he,MultilinearMap.map_smul_univ,
      Units.coe_prod,smul_comm]
    simp only [RingHom.id_apply]
  | add x y hx hy => rw [map_add,map_add,hx,hy,smul_add]

omit [Fintype X] in
theorem commute {g h : H}
    (he : ∀ v, M.move g (M.move h v) = M.move h (M.move g v))
    (z : ⨂[F] x, V x) :
    M.operator g (M.operator h z) = M.operator h (M.operator g z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod a v => rw [map_smul,map_smul,map_smul,map_smul,M.pure,M.pure,M.pure,M.pure,he]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

end TensorMotion
end GI.Vector.Coordinates
