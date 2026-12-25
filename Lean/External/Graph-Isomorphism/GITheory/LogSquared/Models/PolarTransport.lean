module

public import GITheory.LogSquared.Models.PolarFacts
public import GITheory.LogSquared.Models.Basis

@[expose] public section

/-!
# Transport the kernel estimate along a similarity of quadratic forms
-/

namespace GI.LogSquared.Models
open Matrix Module GI.Simple.ClassicalBridge _root_.CFSG.Open
open scoped MatrixGroups
variable {F V : Type} [Field F] [Finite F] [AddCommGroup V] [Module F V] [Finite V]
    {I : Type} [Fintype I] [DecidableEq I] {Q : QuadraticForm F V}


theorem standard_center (R : QuadraticForm F (I → F))
    (hm : 20 ≤ finrank F (I → F)) (hr : R.polarBilin.Nondegenerate) :
    (scalars I F).subgroupOf (matrixOmega R) = Subgroup.center (matrixOmega R) := by
  apply le_antisymm
  · rw [scalars,← GeneralLinearGroup.center_eq_range_scalar]
    exact Subgroup.comap_center_le_center (Subgroup.subtype_injective _)
  let e := (columns.symm.subgroupMap _).trans (MulEquiv.subgroupCongr (omega_map R))
  intro g hg
  obtain ⟨x,rfl⟩ := e.surjective g
  have hx : x ∈ Subgroup.center (Orthogonal.omegaGroup R) :=
    Subgroup.map_center_le_center (f := e.symm.toMonoidHom)
      e.symm.surjective ⟨_,hg,e.symm_apply_apply x⟩
  have hq : Height.OuterBudget.Quad.Regular R := ⟨hr,by omega,.inr (by omega),by omega⟩
  obtain ⟨c,hc,he⟩ := hq.centralizer (by omega) x.val (fun k hk =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hx ⟨k,hk⟩).symm)
  refine ⟨Units.mk0 c hc,columns.injective ?_⟩
  refine Eq.trans ?_ (columns.apply_symm_apply x.val).symm
  ext v i
  rw [he,columns_apply]
  change (Matrix.scalar _ c *ᵥ v) i = _
  simp [Matrix.scalar,Matrix.mulVec_diagonal]

theorem polar_transport (hn : 20 ≤ finrank F V) (hr : Q.polarBilin.Nondegenerate)
    (f : (I → F) → F) (e : (I → F) ≃ₗ[F] V) {a : F} (ha : a ≠ 0)
    (he : ∀ x, Q (e x) = a * f x)
    (h : SmallCentralKernel (StatedProj (StatedOmega f))) :
    SmallCentralKernel (Central (Orthogonal.omegaGroup Q)) := by
  let _ := Module.Finite.of_finite (R := F) (M := V)
  let R := Q.comp e.toLinearMap
  have hi : matrixIsometries f = matrixIsometries R := by
    unfold matrixIsometries
    congr 1
    ext g
    change (∀ x, f (g.val *ᵥ x) = f x) ↔ ∀ x, Q (e (g.val *ᵥ x)) = Q (e x)
    simp only [he,mul_right_inj' ha]
  change SmallCentralKernel (projective (matrixOmega f)) at h
  have hm : matrixOmega f = matrixOmega R := by rw [matrixOmega,hi]
  rw [hm] at h
  have hc := standard_center R (e.finrank_eq.symm ▸ hn) (polar_basis hr e)
  obtain ⟨u⟩ := change_basis Q e
  let v := u.symm.trans ((columns.symm.subgroupMap _).trans (MulEquiv.subgroupCongr (omega_map R)))
  intro H _ _ _ q hq hz
  exact h.change (QuotientGroup.congr _ _ v ((Subgroup.map_center_eq v).trans hc.symm)) q hq hz

end GI.LogSquared.Models
