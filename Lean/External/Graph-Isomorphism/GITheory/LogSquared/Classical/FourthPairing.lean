module

public import GITheory.LogSquared.Classical.ListTransport
public import Mathlib.LinearAlgebra.Contraction

@[expose] public section

/-!
# The tensor of four duals paired with the primal fourth power
-/

namespace GI.LogSquared.Classical.Twist.Data
open GI.FiniteAlgebra Natural Module Submodule TensorProduct

variable {E V : Type*} [Field E] [AddCommGroup V] [Module E V]

variable [FiniteDimensional E V] {J : Type*} [Group J] (Q : ProjectiveRight E J V)

theorem dual_pair_acts (j : J) (z : Dual E V ⊗[E] Dual E V) :
    dualDistribEquiv E V V ((squareRight (dualAction Q)).act j z) =
      (dualAction (squareRight Q)).act j (dualDistribEquiv E V V z) := by
  induction z with
  | tmul f g =>
    apply LinearMap.ext
    intro w
    induction w with
    | tmul x y =>
      rw [dual_apply]
      change dualDistribEquiv E V V
        (TensorProduct.congr ((dualAction Q).act j) ((dualAction Q).act j) (f ⊗ₜ[E] g))
          (x ⊗ₜ[E] y) =
        dualDistribEquiv E V V (f ⊗ₜ[E] g)
          ((TensorProduct.congr (Q.act j) (Q.act j)).symm (x ⊗ₜ[E] y))
      rw [congr_tmul,congr_symm,congr_tmul,dualDistribEquiv_tmul_tmul,
        dualDistribEquiv_tmul_tmul,dual_apply,dual_apply]
    | add x y hx hy => rw [map_add,map_add,hx,hy]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

noncomputable def pairing (E V : Type*) [Field E] [AddCommGroup V] [Module E V]
    [FiniteDimensional E V] : Fourth E (Dual E V) ≃ₗ[E] Dual E (Fourth E V) :=
  (TensorProduct.congr (dualDistribEquiv E V V) (dualDistribEquiv E V V)).trans
    (dualDistribEquiv E _ _)

theorem pairing_apply (a b c d : Dual E V) (w x y z : V) :
    pairing E V ((a ⊗ₜ[E] b) ⊗ₜ[E] (c ⊗ₜ[E] d)) ((w ⊗ₜ[E] x) ⊗ₜ[E] (y ⊗ₜ[E] z)) =
      (a w * b x) * (c y * d z) := by
  simp only [pairing,LinearEquiv.trans_apply,congr_tmul,dualDistribEquiv_tmul_tmul]
  ac_rfl

omit [FiniteDimensional E V] in
theorem square_intertwine {W : Type*} [AddCommGroup W] [Module E W]
    (R : ProjectiveRight E J W) (i : V ≃ₗ[E] W) (j : J)
    (hi : ∀ x, i (Q.act j x) = R.act j (i x)) (z : V ⊗[E] V) :
    TensorProduct.congr i i ((squareRight Q).act j z) =
      (squareRight R).act j (TensorProduct.congr i i z) := by
  induction z with
  | tmul x y =>
    change TensorProduct.congr i i (TensorProduct.congr (Q.act j) (Q.act j) (x ⊗ₜ[E] y)) =
      TensorProduct.congr (R.act j) (R.act j) (TensorProduct.congr i i (x ⊗ₜ[E] y))
    rw [congr_tmul,congr_tmul,congr_tmul,congr_tmul,hi,hi]
  | add x y hx hy => rw [map_add,map_add,map_add,map_add,hx,hy]

noncomputable abbrev fourthGroup (K X : Type*) [Field K] [AddCommGroup X] [Module K X] :
    AddCommGroup (Fourth K X) := inferInstance

noncomputable scoped instance dualFourthGroup : AddCommGroup (Fourth E (Dual E V)) :=
  fourthGroup E (Dual E V)

theorem pairing_acts (j : J) (z : Fourth E (Dual E V)) :
    pairing E V ((squareRight (squareRight (dualAction Q))).act j z) =
      (dualAction (squareRight (squareRight Q))).act j (pairing E V z) := by
  rw [pairing,LinearEquiv.trans_apply,LinearEquiv.trans_apply,← dual_pair_acts (squareRight Q)]
  apply congrArg (dualDistribEquiv E _ _)
  exact square_intertwine (squareRight (dualAction Q)) (dualAction (squareRight Q)) (dualDistribEquiv E V V) j (dual_pair_acts Q j) z

end GI.LogSquared.Classical.Twist.Data

