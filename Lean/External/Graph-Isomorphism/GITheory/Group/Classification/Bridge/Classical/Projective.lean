module

public import GITheory.Group.Simple.Factors
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

/-!
# From ambient scalars to the full center

The native matrix models use a subgroup of GL modulo its intersection
with the scalar matrices. A simple perfect quotient has trivial center,
so that intersection already contains every central element of the
subgroup. This applies even when an equivalence changes the ambient
matrix representation.
-/

namespace GI.Simple.ClassicalBridge

open Matrix

variable {I K : Type} [Fintype I] [DecidableEq I] [Field K]

/-- The ambient scalar matrices of `CFSG.Open.StatedScalars`. -/
def scalars (I K : Type) [Fintype I] [DecidableEq I] [Field K] :
    Subgroup (GL I K) :=
  (GeneralLinearGroup.scalar I).range

instance scalars_normal : (scalars I K).Normal := by
  rw [scalars, ← GeneralLinearGroup.center_eq_range_scalar]
  infer_instance

/-- The quotient appearing in the native classical model witnesses. -/
abbrev projective (H : Subgroup (GL I K)) :=
  H ⧸ (scalars I K).subgroupOf H

variable {T : Type*} [Group T] [IsSimpleGroup T] [Group.IsPerfect T]
  {H : Subgroup (GL I K)}

/-- Equality follows from the *target* hypotheses and uses no
absolute irreducibility assumption on the subgroup of GL. -/
theorem scalars_eq_center (e : T ≃* projective H) :
    (scalars I K).subgroupOf H = Subgroup.center H := by
  refine le_antisymm ?_ ?_
  · rw [scalars, ← GeneralLinearGroup.center_eq_range_scalar]
    exact Subgroup.comap_center_le_center H.subtype_injective
  · let q := QuotientGroup.mk' ((scalars I K).subgroupOf H)
    intro x hx
    have hc : e.symm (q x) ∈ Subgroup.center T :=
      Subgroup.map_center_le_center (f := e.symm.toMonoidHom.comp q)
        (e.symm.surjective.comp (QuotientGroup.mk'_surjective _))
        ⟨x,hx,rfl⟩
    rw [center_bot, Subgroup.mem_bot] at hc
    exact (QuotientGroup.eq_one_iff x).mp
      (e.symm.injective (hc.trans (map_one e.symm).symm))

/-- Reverse the native witness and transport the projective group
along an equivalence of the underlying matrix groups. -/
theorem center_quotient {A : Type*} [Group A] (f : A ≃* H)
    (h : Nonempty (T ≃* projective H)) :
    Nonempty ((A ⧸ Subgroup.center A) ≃* T) := by
  obtain ⟨e⟩ := h
  have he : (Subgroup.center A).map f = (scalars I K).subgroupOf H :=
    (Subgroup.map_center_eq f).trans (scalars_eq_center e).symm
  exact ⟨(QuotientGroup.congr _ _ f he).trans e.symm⟩

end GI.Simple.ClassicalBridge
