module

public import GIReduce.Bound.Ordinary.TopPrincipal.Quartic.Independent.Fixed

@[expose] public section

/-!
# Regrouping the fourth tensor power of an independent operator
-/

noncomputable section

namespace GI.Vector.Coordinates.Independent

open GI.FiniteAlgebra Module Equiv PiTensorProduct
open scoped TensorProduct

variable {F G U I : Type} [Field F] [Group G] [AddCommGroup U] [Module F U]
    {ρ : LinearRight F G U} {π : G →* Perm I}
    {V : I → Type} [∀ i, AddCommGroup (V i)] [∀ i, Module F (V i)]

open GI.Vector.Affine.Frame
attribute [local instance] FourthPower.spaceGroup FourthPower.spaceModule

theorem fourth_square {Y : Type} [AddCommGroup Y] [Module F Y]
    (e : U ≃ₗ[F] Y) (A : U ≃ₗ[F] U) (B : Y ≃ₗ[F] Y)
    (he : ∀ x, e (A x) = B (e x)) (v : FourthPower.Space F U) :
    fourth F e (fourth F A v) = fourth F B (fourth F e v) := by
  have h : A.trans e = e.trans B := LinearEquiv.ext he
  have k := LinearEquiv.congr_fun (congrArg (fourth F) h) v
  simpa only [fourth,TensorProduct.congr_trans,LinearEquiv.trans_apply] using k

namespace Route

variable (w : Route π) (M : TensorMotion F V G) (hπ : M.π = π)

abbrev four : (⨂[F] i, FourthPower.Space F (V i)) ≃ₗ[F]
    (⨂[F] i, FourthPower.Space F (V i)) :=
  permute F (fun i => FourthPower.Space F (V i)) w.source
    (fun i => fourth F (w.lift M hπ i))

private theorem power_cast {a b c : I} (e : a = b) (L : V a ≃ₗ[F] V c)
    (v : ∀ j, FourthPower.Space F (V j)) :
    fourth F (retarget e L) (v b) = fourth F L (v a) := by
  subst b
  rfl

theorem four_slot (v : ∀ i, FourthPower.Space F (V i)) (i : I) :
    fourth F (w.lift M hπ i) (v (w.source i)) = M.fourth.move (w.letter i) v i :=
  power_cast _ _ _

theorem four_pure (v : ∀ i, FourthPower.Space F (V i)) :
    w.four M hπ (PiTensorProduct.tprod F v) = PiTensorProduct.tprod F (fun i => M.fourth.move (w.letter i) v i) := by
  rw [four,permute_tprod]
  exact congrArg (PiTensorProduct.tprod F) (funext (w.four_slot M hπ v))

variable [Fintype I] [DecidableEq I] [Module.Finite F U] [Nontrivial U]
    [∀ i, Module.Finite F (V i)] (S : Decompose.System ρ π V)

theorem regroup (v : FourthPower.Space F U) :
    grouped F V (fourth F S.realization.choose (fourth F (w.operator S) v)) =
      w.four S.motion rfl (grouped F V (fourth F S.realization.choose v)) := by
  have he (x : U) : S.realization.choose (w.operator S x) =
      w.tensor S.motion rfl (S.realization.choose x) := S.realization.choose.apply_symm_apply _
  rw [fourth_square _ _ _ he]
  exact grouped_move F V w.source (w.lift S.motion rfl) _

end Route

end GI.Vector.Coordinates.Independent

