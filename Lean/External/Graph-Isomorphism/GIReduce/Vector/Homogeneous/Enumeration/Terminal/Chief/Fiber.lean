module

public import GIReduce.Bound.Ordinary.TopPrincipal.Formal.Stationary
public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Fourth

@[expose] public section

/-!
# Passing independent motions through quotient maps

The middle word in a transport need only act on the representative
quotient. Each transport is an actual element of the label stabilizer.
The argument uses surjectivity of a move on the original factors and
works when the projected space is zero.
-/

noncomputable section

namespace GI.Vector.Coordinates.Independent

open Equiv Module GI.FiniteAlgebra GI.Vector.Affine.Frame PiTensorProduct
open scoped TensorProduct

variable {F G I : Type} [Field F] [Group G]
    {V W : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module F (W i)]

theorem quotient_frame (M : TensorMotion F V G) (q : ∀ i, V i →ₗ[F] W i)
    {x y j : I} (X : W x ≃ₗ[F] W j) (Y : W y ≃ₗ[F] W j)
    (A : W j ≃ₗ[F] W j) (s t u k : G) (h : t * k = u * s)
    (hs : ∀ v, X (q x (M.move s v x)) = q j (v j))
    (ht : ∀ v, Y (q y (M.move t v y)) = q j (v j))
    (hu : ∃ c : Fˣ, ∀ v, q j (M.move u v j) = (c : F) • A (q j (v j))) :
    ∃ c : Fˣ, ∀ v, X (q x (M.move k v x)) = (c : F) • A (Y (q y (v y))) := by
  obtain ⟨a,ha⟩ := M.move_mul t k x
  obtain ⟨b,hb⟩ := M.move_mul u s x
  obtain ⟨c,hc⟩ := hu
  rw [h] at ha
  refine ⟨a⁻¹*(b*c),fun v => ?_⟩
  obtain ⟨v,rfl⟩ := M.move_surjective t v
  have he := congrArg (fun v => X (q x v)) ((ha v).symm.trans (hb v))
  rw [map_smul,map_smul,map_smul,map_smul,hs,hc] at he
  rw [ht,Units.val_mul,Units.val_mul,mul_smul,mul_smul,← he,
    ← mul_smul,← Units.val_mul,inv_mul_cancel,Units.val_one,one_smul]

attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

variable {H : Type} [Group H] {π : G →* Perm I} (r : Route π)
    (M : TensorMotion F V G) (hπ : M.π = π)
    (q : ∀ i, FourthPower.Space F (V i) →ₗ[F] W i) (T : TensorMotion F W H) (w : H)

theorem Route.quotient_four [Fintype I]
    (h : ∀ i, ∃ c : Fˣ, ∀ v, q i (M.fourth.move (r.letter i) v i) =
      (c : F) • T.move w (fun j => q j (v j)) i) :
    ∃ c : Fˣ, ∀ v,
      PiTensorProduct.map q (r.four M hπ v) = (c : F) • T.operator w (PiTensorProduct.map q v) := by
  choose c hc using h
  refine ⟨∏ i, c i,fun v => ?_⟩
  induction v using PiTensorProduct.induction_on with
  | smul_tprod a v =>
    have he : (fun i => q i (M.fourth.move (r.letter i) v i)) =
        fun i => (c i : F) • T.move w (fun j => q j (v j)) i :=
      funext fun i => hc i v
    rw [map_smul,map_smul,map_smul,map_smul,r.four_pure,PiTensorProduct.map_tprod,
      PiTensorProduct.map_tprod,T.pure,he,MultilinearMap.map_smul_univ,Units.coe_prod,smul_comm]
    simp only [RingHom.id_apply]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy,smul_add]

end GI.Vector.Coordinates.Independent

end
