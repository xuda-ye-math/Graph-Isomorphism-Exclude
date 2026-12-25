module

public import GITheory.Group.Classification.Bridge.Classical.Projective
public import GITheory.Group.Orthogonal.Projective

@[expose] public section

/-!
# The derived quadratic isometry group in matrix coordinates

Work with the scalar-valued quadratic function itself. In particular
its full isometry group is used in characteristic two as well.
-/

namespace GI.Simple.ClassicalBridge

open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

/-- The isometry equations expanded by the native matrix elaborator. -/
def matrixIsometries (Q : (I → K) → K) : Subgroup (GL I K) :=
  Subgroup.closure {g : GL I K | ∀ v, Q (g.val *ᵥ v) = Q v}

/-- The ambient subgroup commutator in `CFSG.Open.StatedOmega`. -/
abbrev matrixOmega (Q : (I → K) → K) : Subgroup (GL I K) :=
  ⁅matrixIsometries Q,matrixIsometries Q⁆

/-- Column vector coordinates preserve the order of composition. -/
noncomputable def columns : GL I K ≃* ((I → K) ≃ₗ[K] (I → K)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K (I → K))

theorem columns_apply (g : GL I K) (v : I → K) : columns g v = g.val *ᵥ v := rfl

theorem isometries_map (Q : (I → K) → K) :
    (Orthogonal.group Q).map columns.symm.toMonoidHom = matrixIsometries Q := by
  have he : {g : GL I K | ∀ v, Q (g.val *ᵥ v) = Q v} =
      ((Orthogonal.group Q).map columns.symm.toMonoidHom : Set (GL I K)) := by
    ext g
    rw [SetLike.mem_coe,Subgroup.mem_map_equiv,Orthogonal.mem_group]
    rfl
  rw [matrixIsometries,he,Subgroup.closure_eq]

theorem omega_map (Q : QuadraticForm K (I → K)) :
    (Orthogonal.omegaGroup Q).map columns.symm.toMonoidHom = matrixOmega Q := by
  rw [Orthogonal.omegaGroup,Subgroup.map_commutator,isometries_map]

variable {T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T] [Finite K]

theorem orthogonal (Q : QuadraticForm K (I → K)) (hr : Q.radical = ⊥)
    (hd : 3 ≤ Fintype.card I)
    (h : Nonempty (T ≃* projective (matrixOmega Q))) :
    ProjectiveOrthogonal.{_,0} T := by
  refine ⟨K,I → K,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,
    Q,hr,by rwa [Module.finrank_pi],?_⟩
  exact center_quotient
    ((columns.symm.subgroupMap _).trans (MulEquiv.subgroupCongr (omega_map Q))) h

end GI.Simple.ClassicalBridge
