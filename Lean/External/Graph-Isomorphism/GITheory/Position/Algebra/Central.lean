module

public import GITheory.Position.Algebra.Tests
public import GITheory.Algebra.Finite.Inner

@[expose] public section

/-!
# Centralizing lifts of a perfect subgroup

On a finite semisimple coefficient ring, a commutator of two label-fixing
automorphisms is inner. Correct its lift by a unit in the projection
kernel. Perfection then makes the centralizing lifts surject.
-/

namespace GI.Position.LiftCover

open FiniteAlgebra
open scoped commutatorElement

variable {E S R : Type*} [Group E] [Group S] [Ring R] (M : LiftCover E S R)

/-- Taking a derived subgroup does not change a perfect image. -/
theorem derived_image {q : E →* S} {C : Subgroup E} {K : Subgroup S} [Group.IsPerfect K]
    (h : C.map q = K) : (⁅C,C⁆ : Subgroup E).map q = K := by
  rw [Subgroup.map_commutator, h, Subgroup.commutator_eq_self]

def centerOver (K : Subgroup S) : Subgroup E where
  carrier := {g | M.q g ∈ K ∧ ∀ b : M.B, M.conjugate g b = b}
  one_mem' := ⟨by simp, M.conjugate_one⟩
  mul_mem' {x y} hx hy := ⟨by rw [map_mul]; exact K.mul_mem hx.1 hy.1,
    fun b => by rw [M.conjugate_mul,hy.2,hx.2]⟩
  inv_mem' {x} hx := by
    refine ⟨by rw [map_inv]; exact K.inv_mem hx.1,fun b => ?_⟩
    calc M.conjugate x⁻¹ b = M.conjugate x⁻¹ (M.conjugate x b) := by rw [hx.2]
         _ = b := by rw [← M.conjugate_mul, inv_mul_cancel, M.conjugate_one]

theorem center_q {K : Subgroup S} {g : E} (hg : g ∈ M.centerOver K) : M.q g ∈ K := hg.1

theorem center_commutes {K : Subgroup S} {g : E} (hg : g ∈ M.centerOver K)
    {x : R} (hx : x ∈ M.B) : Commute (M.act g) x := by
  let b : M.B := ⟨x,hx⟩
  show M.act g * (b : R) = (b : R) * M.act g
  rw [M.slide, ((M.centerOver K).inv_mem hg).2]

theorem commutator_lift [Finite R] [IsSemisimpleRing M.B]
    {K : Subgroup S} {g h : E} (hg : M.q g ∈ K) (hh : M.q h ∈ K)
    (eg : FixesLabels (M.auto g)) (eh : FixesLabels (M.auto h)) :
    ⁅M.q g,M.q h⁆ ∈ (M.centerOver K).map M.q := by
  obtain ⟨u,hu⟩ := commutator_inner _ _ eg eh
  obtain ⟨l,hl,hlu⟩ := M.realizes u
  have he : M.q (l⁻¹ * ⁅g,h⁆) = ⁅M.q g,M.q h⁆ := by
    rw [map_mul, map_inv, hl, inv_one, one_mul, map_commutatorElement]
  refine ⟨l⁻¹ * ⁅g,h⁆,⟨?_,?_⟩,he⟩
  · rw [he, commutatorElement_def]
    exact K.mul_mem (K.mul_mem (K.mul_mem hg hh) (K.inv_mem hg)) (K.inv_mem hh)
  · intro b
    have hc : M.conjugate ⁅g,h⁆ b = ↑u * b * (↑u⁻¹ : M.B) := by
      simp only [commutatorElement_def,M.conjugate_mul]
      exact hu b
    have hv : M.act l⁻¹ = (↑(↑u⁻¹ : M.B) : R) := by
      have hu' := congrArg M.B.subtype u.mul_inv
      change (↑(↑u : M.B) : R) * (↑(↑u⁻¹ : M.B) : R) = 1 at hu'
      rw [← hlu] at hu'
      rw [← M.left_cancel' l (↑(↑u⁻¹ : M.B) : R), hu', mul_one]
    have hl' : M.conjugate ⁅g,h⁆ b = M.conjugate l b := by
      apply Subtype.ext
      rw [hc, conjugate_def, hlu, hv]
      rfl
    rw [M.conjugate_mul, hl', ← M.conjugate_mul, inv_mul_cancel, M.conjugate_one]

theorem center_onto [Finite R] [IsSemisimpleRing M.B] {K : Subgroup S} [Group.IsPerfect K]
    (he : ∀ g, M.q g ∈ K → FixesLabels (M.auto g)) :
    (M.centerOver K).map M.q = K := by
  refine le_antisymm (Subgroup.map_le_iff_le_comap.mpr fun _ h => M.center_q h) ?_
  conv_lhs => rw [← Subgroup.commutator_eq_self (H := K)]
  apply Subgroup.commutator_le.mpr
  intro x hx y hy
  obtain ⟨g,rfl⟩ := M.onto x
  obtain ⟨h,rfl⟩ := M.onto y
  exact M.commutator_lift hx hy (he g hx) (he h hy)

end GI.Position.LiftCover
