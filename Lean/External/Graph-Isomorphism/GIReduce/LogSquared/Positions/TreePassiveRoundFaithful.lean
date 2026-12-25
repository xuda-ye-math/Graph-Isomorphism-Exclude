module

public import GIReduce.LogSquared.Positions.TreePassiveRoundSummary
public import GITheory.LogSquared.Positions.ImageTest

@[expose] public section

/-!
# Derive the period exponent of a faithful right action in any coordinates
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra Module Discrepancy
variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]

private def inBasis {n : ℕ} (e : V ≃ₗ[F] (Fin n → F)) :
    (V ≃ₗ[F] V) →* ((Fin n → F) ≃ₗ[F] (Fin n → F)) where
  toFun f := e.symm.trans (f.trans e)
  map_one' := LinearEquiv.ext fun _ => e.apply_symm_apply _
  map_mul' f g := LinearEquiv.ext fun x => by
    change e (f (g (e.symm x))) = e (f (e.symm (e (g (e.symm x)))))
    rw [e.symm_apply_apply]

private theorem basis_injective {n : ℕ} (e : V ≃ₗ[F] (Fin n → F)) :
    Function.Injective (inBasis e) := by
  intro f g h
  apply LinearEquiv.ext
  intro x
  have he := DFunLike.congr_fun h (e x)
  change e (f (e.symm (e x))) = e (g (e.symm (e x))) at he
  rw [e.symm_apply_apply] at he
  exact e.injective he

theorem faithful_action_periods [Finite F] [Module.Finite F V] (ρ : LinearRight F G V)
    (hf : Function.Injective (Test.matrix ρ)) :
    Periods G (2^(finrank F V * Nat.clog 2 (Nat.card F))) := by
  let _ := Fintype.ofFinite F
  let e := (Module.finBasis F V).equivFun
  let M := Matrix.GeneralLinearGroup.toLin.trans
    (LinearMap.GeneralLinearGroup.generalLinearEquiv F (Fin (finrank F V) → F))
  have h := faithful_periods (M.symm.toMonoidHom.comp ((inBasis e).comp (Test.matrix ρ)))
    (M.symm.injective.comp ((basis_injective e).comp hf))
  rwa [Nat.card_fin] at h

end Passive

end Mixed
end GI.LogSquared.Positions
end

