module

public import GITheory.LogSquared.Models.Decode
public import GITheory.LogSquared.Classical.CatalogCover
public import GITheory.Group.Height.Outer.Orthogonal.Levi.Centralizer

@[expose] public section

/-!
# Central elements of the selected matrix groups are scalar
-/

namespace GI.LogSquared.Models
open Matrix GI.ClassicalGroup
open scoped MatrixGroups

variable {T F : Type} [Group T] [Field F]

open GI.LogSquared.Classical.Twist.Data
open _root_.CFSG.Open GI.Simple.ClassicalBridge

variable {I : Type} [Fintype I] [DecidableEq I] {H : Subgroup (GL I F)} {n : ℕ}

/-- We identify the entire scalar subgroup, including its reverse inclusion. -/
def ScalarCenter (H : Subgroup (GL I F)) : Prop :=
  (scalars I F).subgroupOf H = Subgroup.center H

theorem catalogue_center (h : CatalogCover H) : ScalarCenter H := by
  have : Group.IsPerfect H := h.perfect
  have : IsSimpleGroup (projective H) := h.simple
  have : Group.IsPerfect (projective H) := Group.IsPerfect.ofSurjective
    (f := QuotientGroup.mk' ((scalars I F).subgroupOf H)) (QuotientGroup.mk'_surjective _)
  exact scalars_eq_center (MulEquiv.refl (projective H))

noncomputable def omegaCoords (A : Matrix (Fin n) (Fin n) F) :
    Orthogonal.omegaGroup (quadratic A) ≃* matrixOmega (value A) :=
  ((columns.symm.subgroupMap _).trans (MulEquiv.subgroupCongr (omega_map (quadratic A)))).trans
    (MulEquiv.subgroupCongr (omega_value A).symm)

theorem omegaCoords_apply (A : Matrix (Fin n) (Fin n) F)
    (g : Orthogonal.omegaGroup (quadratic A)) :
    columns (omegaCoords A g).val = g.val :=
  columns.apply_symm_apply _

theorem polar_center [Finite F] (A : Matrix (Fin n) (Fin n) F)
    (hm : 20 ≤ n) (hr : (quadratic A).polarBilin.Nondegenerate) :
    ScalarCenter (matrixOmega (value A)) := by
  apply le_antisymm
  · rw [scalars,← GeneralLinearGroup.center_eq_range_scalar]
    exact Subgroup.comap_center_le_center (Subgroup.subtype_injective _)
  intro g hg
  obtain ⟨x,rfl⟩ := (omegaCoords A).surjective g
  have hx : x ∈ Subgroup.center (Orthogonal.omegaGroup (quadratic A)) := by
    exact Subgroup.map_center_le_center (f := (omegaCoords A).symm.toMonoidHom)
      (omegaCoords A).symm.surjective ⟨_,hg,(omegaCoords A).symm_apply_apply x⟩
  have hd : Module.finrank F (Fin n → F) = n := by rw [Module.finrank_pi,Fintype.card_fin]
  have hq : Height.OuterBudget.Quad.Regular (quadratic A) :=
    ⟨hr,by omega,.inr (by omega),by omega⟩
  obtain ⟨c,hc,he⟩ := hq.centralizer (by omega) x.val (fun k hk =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp hx ⟨k,hk⟩).symm)
  refine ⟨Units.mk0 c hc,columns.injective ?_⟩
  refine Eq.trans ?_ (omegaCoords_apply A x).symm
  ext v i
  rw [he,columns_apply]
  change (Matrix.scalar _ c *ᵥ v) i = _
  simp [Matrix.scalar,Matrix.mulVec_diagonal]

end GI.LogSquared.Models

