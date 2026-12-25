module

public import GITheory.Position.Batches.Tests

@[expose] public section

/-!
# Pulling a test algebra back along a corrected span map

Conjugation by the span map carries induced coefficients back to induced
coefficients. The pullback of a chosen lift is itself a corrected lift
of the conjugate element. It may use a different correction, which only
multiplies it by an induced coefficient unit on the right.
-/

namespace GI.Position.Batches

open Module MulOpposite

variable {F H V C : Type*} [Field F] [Group H] [AddCommGroup V] [Module F V]
  [Ring C] [Algebra F C] [Module Cᵐᵒᵖ V] [IsScalarTower F Cᵐᵒᵖ V]
  {U W : Submodule F V} {e : V ≃ₗ[F] V} (he : U.map e.toLinearMap = W)

def pull : RowEnd F W ≃ₐ[F] RowEnd F U :=
  AlgEquiv.op (LinearEquiv.conjAlgEquiv F (e.ofSubmodules U W he).symm)

theorem pull_apply (b : RowEnd F W) (x : U) :
    ((pull he b).unop x).val = e.symm (b.unop (e.ofSubmodules U W he x)).val :=
  LinearEquiv.ofSubmodules_symm_apply _ _ _

theorem pull_intertwine (b : RowEnd F W) (x : U) :
    e ((pull he b).unop x).val = (b.unop (e.ofSubmodules U W he x)).val := by
  rw [pull_apply,LinearEquiv.apply_symm_apply]

namespace Context

variable (D : Context F H V C) {z : H} {c : Cˣ}
    (hz : U.map (D.move z c).toLinearMap = W)

theorem pull_induced {a : RowEnd F W} (ha : a ∈ induced C W) : pull hz a ∈ induced C U := by
  obtain ⟨b,hb⟩ := (induced_iff C W _).mp ha
  obtain ⟨d,hd⟩ := D.move_inv z c
  rw [induced_iff]
  refine ⟨(↑d⁻¹ : C)*b*d.val,fun x => ?_⟩
  rw [pull_apply, hb, LinearEquiv.ofSubmodules_apply, ← D.move_conj z⁻¹ d b,
    ← hd, LinearEquiv.symm_symm]

theorem move_conjugate (g z : H) (u c : Cˣ) :
    ∃ a : Cˣ, ((D.move z c).trans (D.move g u)).trans (D.move z c).symm =
      D.move (z*g*z⁻¹) a := by
  obtain ⟨v,hv⟩ := D.move_mul z g c u
  obtain ⟨w,hw⟩ := D.move_inv z c
  rw [hv,hw]
  exact D.move_mul _ _ _ _

theorem pull_lift {g : H} {u : Cˣ} (hu : W.map (D.move g u).toLinearMap = W) :
    ∃ a : Cˣ, ∃ ha : U.map (D.move (z*g*z⁻¹) a).toLinearMap = U,
      pull hz (restrictTo hu).val = (restrictTo ha).val := by
  obtain ⟨a,he⟩ := D.move_conjugate g z u c
  have ha : U.map (D.move (z*g*z⁻¹) a).toLinearMap = U := by
    rw [← he]
    exact carry_mul (carry_mul hz hu) (carry_inv hz)
  refine ⟨a,ha,row_ext fun x => Subtype.ext ?_⟩
  rw [pull_apply,restrict_apply,restrict_apply,LinearEquiv.ofSubmodules_apply,← he,
    LinearEquiv.trans_apply,LinearEquiv.trans_apply]

namespace Corrections

variable {D} {M N : Subgroup H} (E : D.Corrections M U) (E' : D.Corrections N W)
    (L : Subgroup (D.batchGroup M U)) (L' : Subgroup (D.batchGroup N W))

theorem pull_test (hz : U.map (D.move z c).toLinearMap = W)
    (hl : ∀ g ∈ L', z*g.val*z⁻¹ ∈ M ∧
      ∀ hg : z*g.val*z⁻¹ ∈ D.batchGroup M U, ⟨z*g.val*z⁻¹,hg⟩ ∈ L) :
    E'.testAlgebra L' ≤ (E.testAlgebra L).comap (pull hz).toAlgHom := by
  change (E'.testAlgebra L').toSubmodule ≤
    ((E.testAlgebra L).comap (pull hz).toAlgHom).toSubmodule
  rw [E'.testAlgebra_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨g,hg,b,hb,rfl⟩
  obtain ⟨a,ha,he⟩ := D.pull_lift hz (E'.carries g)
  let j : D.batchGroup M U := ⟨_,(hl g hg).1,a,ha⟩
  have hj : j ∈ L := (hl g hg).2 j.property
  obtain ⟨d,hd⟩ := D.restrict_diff_unit (E.carries j) ha
  change pull hz ((restrictTo (E'.carries g)).val * b) ∈ E.testAlgebra L
  rw [map_mul, he, hd]
  exact (E.testAlgebra L).mul_mem
    ((E.testAlgebra L).mul_mem (E.lift_mem hj) (E.induced_le L d.val.property))
    (E.induced_le L (D.pull_induced hz hb))

end Corrections
end Context
end GI.Position.Batches
