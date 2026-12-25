module

public import GIReduce.Algebra.Finite.Quotient

@[expose] public section

/-!
# Canonical reduction of a supplied spanning list

Although the pivots themselves depend on the supplied rows, the
composite reduction operator is determined by the row space and
the order of coordinates. Subtract that operator from the identity
and apply it to the fixed ambient basis. Extracting independent rows
from this list gives a canonical basis computed from any generators.
-/

namespace GI.FiniteAlgebra

open Module

variable {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]
  (c : V →ₗ[F] F) (xs ys : List V)

theorem no_pivot : xs.find? (fun x => decide (c x ≠ 0)) = none ↔ rowSpan F xs ≤ c.ker := by
  rw [List.find?_eq_none, rowSpan,Submodule.span_le]
  constructor
  · intro h x hx
    exact LinearMap.mem_ker.mpr (of_not_not fun he => h x hx (decide_eq_true he))
  · intro h x hx e
    exact of_decide_eq_true e (LinearMap.mem_ker.mp (h hx))

theorem strip_kills (h : ¬rowSpan F xs ≤ c.ker) (z : V) : c (stripPivot c xs z) = 0 := by
  unfold stripPivot
  split
  next h' => exact False.elim (h ((no_pivot c xs).mp h'))
  next y hy =>
    have hc : c y ≠ 0 := of_decide_eq_true (List.find?_some
      (p := fun x => decide (c x ≠ 0)) hy)
    rw [LinearMap.sub_apply, LinearMap.id_apply,LinearMap.smulRight_apply,
      map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,inv_mul_cancel₀ hc,mul_one,sub_self]

theorem strip_difference (h : rowSpan F xs = rowSpan F ys) (z : V) :
    stripPivot c xs z - stripPivot c ys z ∈ rowSpan F (projectRows c xs) := by
  by_cases he : rowSpan F xs ≤ c.ker
  · have he' := h ▸ he
    rw [stripPivot,stripPivot,(no_pivot c xs).mpr he,(no_pivot c ys).mpr he']
    exact (sub_self z).symm ▸ Submodule.zero_mem _
  rw [projectRows_correct (linearOnSpace_of_linearMap c (rowSpan F xs)) le_rfl]
  have hy := sub_stripPivot c ys z
  rw [← h] at hy
  refine ⟨?_,?_⟩
  · simpa only [sub_sub_sub_cancel_left] using
      (rowSpan F xs).sub_mem hy (sub_stripPivot c xs z)
  · rw [map_sub,strip_kills c xs he,strip_kills c ys (h ▸ he),sub_zero]

theorem reduction_unique (cs : List (V →ₗ[F] F)) (h : rowSpan F xs = rowSpan F ys)
    (sep : ∀ z ∈ rowSpan F xs, (∀ c ∈ cs, c z = 0) → z = 0) :
    reduceRows xs cs = reduceRows ys cs := by
  induction cs generalizing xs ys with
  | nil => rfl
  | cons c cs ih =>
    have h₁ := projectRows_correct (linearOnSpace_of_linearMap c (rowSpan F xs)) le_rfl
    have h₂ := projectRows_correct (linearOnSpace_of_linearMap c (rowSpan F ys)) le_rfl
    have hp : rowSpan F (projectRows c xs) = rowSpan F (projectRows c ys) := by
      ext z
      rw [h₁,h₂,h]
    have hs (z : V) (hz : z ∈ rowSpan F (projectRows c xs)) (hh : ∀ c ∈ cs, c z = 0) :
        z = 0 := by
      obtain ⟨hx,hc⟩ := (h₁ z).mp hz
      exact sep z hx (by simpa [hc] using hh)
    rw [reduceRows,reduceRows,← ih _ _ hp hs]
    apply LinearMap.ext
    intro z
    have hk := LinearMap.mem_ker.mp (reduceRows_zero _ _ hs (strip_difference c xs ys h z))
    rw [map_sub, sub_eq_zero] at hk
    exact hk

variable {n : ℕ} (b : Basis (Fin n) F V)

noncomputable def canonicalRows : List V :=
  let R := reduceRows xs ((List.finRange n).map b.coord)
  ((List.finRange n).map b).map (LinearMap.id - R : V →ₗ[F] V)

theorem canonical_span : rowSpan F (canonicalRows xs b) = rowSpan F xs := by
  rw [canonicalRows,rowSpan_map,rowSpan_basis]
  apply le_antisymm
  · rintro _ ⟨z,_,rfl⟩
    exact sub_reduceRows _ _ _
  · intro z hz
    refine ⟨z,Submodule.mem_top,?_⟩
    rw [LinearMap.sub_apply,LinearMap.id_apply,sub_eq_self]
    apply LinearMap.mem_ker.mp
    refine reduceRows_zero _ _ ?_ hz
    intro y _ hy
    exact b.ext_elem fun i => by
      rw [map_zero,Finsupp.zero_apply]
      exact hy _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩)

theorem canonical_eq (h : rowSpan F xs = rowSpan F ys) :
    canonicalRows xs b = canonicalRows ys b := by
  have he := reduction_unique xs ys ((List.finRange n).map b.coord) h (by
    intro z _ hz
    exact b.ext_elem fun i => by
      rw [map_zero,Finsupp.zero_apply]
      exact hz _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
  rw [canonicalRows,canonicalRows,he]

noncomputable def canonicalBasisRows := basisRows b (canonicalRows xs b)

theorem canonical_correct :
    let rs := canonicalBasisRows xs b
    rs.length ≤ n ∧ rowSpan F rs = rowSpan F xs ∧ LinearIndependent F rs.get := by
  obtain ⟨h₁,h₂,h₃⟩ := basisRows_correct b (canonicalRows xs b)
  exact ⟨h₁,h₂.trans (canonical_span xs b),h₃⟩

theorem canonical_unique (h : rowSpan F xs = rowSpan F ys) :
    canonicalBasisRows xs b = canonicalBasisRows ys b :=
  congrArg (basisRows b) (canonical_eq xs ys b h)

/-- The implementation receives an ordered ambient basis and its coordinate
functions directly. Neither a generating list for the field nor a search
through possible coefficient vectors is required. -/
def canonicalWith (generators ambient : List V) (coords : List (V →ₗ[F] F)) : List V :=
  let R := reduceRows generators coords
  echelon (ambient.map (LinearMap.id - R : V →ₗ[F] V)) coords

theorem canonicalWith_length (ambient : List V) (coords : List (V →ₗ[F] F)) :
    (canonicalWith xs ambient coords).length ≤ coords.length :=
  echelon_length _ _

theorem canonicalWith_basis :
    canonicalWith xs ((List.finRange n).map b) ((List.finRange n).map b.coord) =
      canonicalBasisRows xs b := rfl

end GI.FiniteAlgebra
