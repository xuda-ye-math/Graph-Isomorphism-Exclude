module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.Motion

public import Mathlib.RingTheory.TensorProduct.Finite

@[expose] public section
/-!
# A projective tensor decomposition and its fourth power

The slots may include factors that later yield one-dimensional outputs.
All slots participate in a single indexed tensor. Regrouping commutes
with the motion on the entire space and raises its global scalar to
the fourth power.
-/

noncomputable section

namespace GI.Vector.Coordinates

open GI.Vector.Affine.Frame GI.FiniteAlgebra Module
open scoped TensorProduct

variable {F U G : Type} [Field F] [AddCommGroup U] [Module F U] [Group G]

structure Decomposition (ρ : LinearRight F G U) where
  X : Type
  [finite : Fintype X]
  [dec : DecidableEq X]
  V : X → Type
  [add : ∀ x, AddCommGroup (V x)]
  [module : ∀ x, Module F (V x)]
  [dim : ∀ x, Module.Finite F (V x)]
  e : U ≃ₗ[F] ⨂[F] x, V x
  motion : TensorMotion F V G
  acts : ∀ g, ∃ c : Fˣ, ∀ v, e (ρ.act g v) = (c : F) • motion.operator g (e v)

attribute [instance] Decomposition.finite Decomposition.dec Decomposition.add
  Decomposition.module Decomposition.dim

theorem double_motion {W : Type} [AddCommGroup W] [Module F W]
    (e : U ≃ₗ[F] W) (ρ : LinearRight F G U) (g : G) (a : W ≃ₗ[F] W)
    (c : Fˣ) (hc : ∀ x, e (ρ.act g x) = (c : F) • a (e x)) (v : U ⊗[F] U) :
    TensorProduct.congr e e ((GI.Auxiliary.Residue.diagonal ρ ρ).act g v) =
      ((c^2 : Fˣ) : F) • TensorProduct.congr a a (TensorProduct.congr e e v) := by
  induction v using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,smul_add]
  | tmul x y =>
    rw [GI.Auxiliary.Residue.diagonal_pure,TensorProduct.congr_tmul,
      TensorProduct.congr_tmul,TensorProduct.congr_tmul,hc,hc,TensorProduct.smul_tmul_smul,
      sq,Units.val_mul]

theorem fourth_motion {W : Type} [AddCommGroup W] [Module F W]
    (e : U ≃ₗ[F] W) (ρ : LinearRight F G U) (g : G) (a : W ≃ₗ[F] W)
    (c : Fˣ) (hc : ∀ x, e (ρ.act g x) = (c : F) • a (e x)) (v : FourthPower.Space F U) :
    fourth F e ((FourthPower.diagonalFour ρ).act g v) =
      ((c^4 : Fˣ) : F) • fourth F a (fourth F e v) := by
  rw [show 4 = 2*2 from rfl,pow_mul]
  exact double_motion (TensorProduct.congr e e) (GI.Auxiliary.Residue.diagonal ρ ρ) g
    (TensorProduct.congr a a) (c^2) (double_motion e ρ g a c hc) v

namespace Decomposition

variable {ρ : LinearRight F G U} (D : Decomposition ρ)

theorem dimensions : finrank F U = ∏ x, finrank F (D.V x) :=
  D.e.finrank_eq.trans (product_dimension F D.V)

def fourth : Decomposition (FourthPower.diagonalFour ρ) where
  X := D.X
  V x := FourthPower.Space F (D.V x)
  dim x := by unfold FourthPower.Space; infer_instance
  e := (Coordinates.fourth F D.e).trans (grouped F D.V)
  motion := D.motion.fourth
  acts g := by
    obtain ⟨c,hc⟩ := D.acts g
    refine ⟨c^4,fun v => ?_⟩
    rw [LinearEquiv.trans_apply,LinearEquiv.trans_apply,
      fourth_motion D.e ρ g _ c hc,map_smul,TensorMotion.operator,grouped_move]
    rfl

end Decomposition
end GI.Vector.Coordinates
