module

public import GIReduce.Bound.Ordinary.Elementary.Coordinates.FourPieces

@[expose] public section

/-!
# Removing the unused letters on a fourth-power quotient

Any operator acting by a scalar on each of the four selected
quotients acts by the product of the four scalars on their tensor.
The four scalars need not agree.
-/

noncomputable section

namespace GI.Vector.Coordinates.Pieces

open GI.Vector.Affine.Frame PiTensorProduct
open scoped TensorProduct

variable {F U : Type} [Field F] [AddCommGroup U] [Module F U]
    (A : Pieces F U) (e : U ≃ₗ[F] U)

theorem scalar (i : A.I) (c : Fˣ)
    (hc : ∀ x, A.q i (e x) = (c : F) • A.q i x) (w : A.W i) :
    A.transition A e i i w = (c : F) • w := by
  change A.q i (e (A.lift i w)) = _
  rw [hc,A.lift_eq]

variable (a : Fin 4 → A.I) (c : Fin 4 → Fˣ)
    (hc : ∀ j x, A.q (a j) (e x) = (c j : F) • A.q (a j) x)

include hc in
theorem induced_scalar (w : A.four.W a) :
    A.induced A e a a w = ((∏ j, c j : Fˣ) : F) • w := by
  induction w using PiTensorProduct.induction_on with
  | smul_tprod r v =>
    have he : (fun i => A.transition A e (a i) (a i) (v i)) =
        fun i => (c i : F) • v i := funext fun i => A.scalar e (a i) (c i) (hc i) (v i)
    rw [map_smul,induced,PiTensorProduct.map_tprod,he,
      MultilinearMap.map_smul_univ,Units.coe_prod,smul_comm]
    simp only [RingHom.id_apply]
  | add x y hx hy => rw [map_add,hx,hy,smul_add]

include hc in
theorem four_scalar (v : FourthPower.Space F U) :
    A.four.q a (fourth F e v) = ((∏ j, c j : Fˣ) : F) • A.four.q a v := by
  have h : ∀ j x, A.q (a j) x = 0 → A.q (a j) (e x) = 0 :=
    fun j x hx => by rw [hc,hx,smul_zero]
  rw [← A.induced_eq A e a a h,A.induced_scalar e a c hc]

theorem four_scalar_exists
    (h : ∀ j, ∃ c : Fˣ, ∀ x, A.q (a j) (e x) = (c : F) • A.q (a j) x) :
    ∃ c : Fˣ, ∀ v, A.four.q a (fourth F e v) = (c : F) • A.four.q a v := by
  choose c hc using h
  exact ⟨_,A.four_scalar e a c hc⟩

end GI.Vector.Coordinates.Pieces
