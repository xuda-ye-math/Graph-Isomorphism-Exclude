module

public import GIReduce.Algebra.Finite.Solve
public import Mathlib.RingTheory.Ideal.Quotient.Operations

@[expose] public section

/-!
# Quotient coordinates and deterministic representatives

A sequence of pivot projections computes a linear normal form modulo the
span of the supplied rows. Its kernel is exactly this span. It gives a
section of the quotient map and a separating list of coordinates on the
quotient. This procedure needs no search over the cosets of the ideal.
-/

namespace GI.FiniteAlgebra

open Module

variable {F V : Type*} [Field F] [DecidableEq F] [AddCommGroup V] [Module F V]

def stripPivot (c : V →ₗ[F] F) (xs : List V) : V →ₗ[F] V :=
  match xs.find? (fun x => decide (c x ≠ 0)) with
  | none => LinearMap.id
  | some y => LinearMap.id - c.smulRight ((c y)⁻¹ • y)

theorem stripPivot_rows (c : V →ₗ[F] F) (xs : List V) :
    projectRows c xs = xs.map (stripPivot c xs) := by
  rw [stripPivot, projectRows]
  cases xs.find? (fun x => decide (c x ≠ 0))
  · simp
  · rfl

theorem sub_stripPivot (c : V →ₗ[F] F) (xs : List V) (z : V) :
    z - stripPivot c xs z ∈ rowSpan F xs := by
  unfold stripPivot
  split
  · rw [LinearMap.id_apply, sub_self]
    exact Submodule.zero_mem _
  next y hy =>
    rw [LinearMap.sub_apply, LinearMap.id_apply, LinearMap.smulRight_apply, sub_sub_cancel]
    exact (rowSpan F xs).smul_mem _ ((rowSpan F xs).smul_mem _
      (row_mem (List.mem_of_find?_eq_some hy)))

def reduceRows (xs : List V) : List (V →ₗ[F] F) → V →ₗ[F] V
  | [] => LinearMap.id
  | c :: cs => (reduceRows (projectRows c xs) cs).comp (stripPivot c xs)

theorem sub_reduceRows (xs : List V) (cs : List (V →ₗ[F] F)) (z : V) :
    z - reduceRows xs cs z ∈ rowSpan F xs := by
  induction cs generalizing xs z with
  | nil =>
    rw [reduceRows, LinearMap.id_apply, sub_self]
    exact Submodule.zero_mem _
  | cons c cs ih =>
    have h := ih (projectRows c xs) (stripPivot c xs z)
    have he := projectRows_correct (linearOnSpace_of_linearMap c (rowSpan F xs)) le_rfl
    have h' := (rowSpan F xs).add_mem (sub_stripPivot c xs z) ((he _).mp h).1
    rwa [sub_add_sub_cancel] at h'

theorem reduceRows_zero (xs : List V) (cs : List (V →ₗ[F] F))
    (sep : ∀ z ∈ rowSpan F xs, (∀ c ∈ cs, c z = 0) → z = 0) :
    rowSpan F xs ≤ (reduceRows xs cs).ker := by
  induction cs generalizing xs with
  | nil =>
    intro z hz
    exact sep z hz (by simp)
  | cons c cs ih =>
    let ys := projectRows c xs
    have h (z : V) : z ∈ rowSpan F ys ↔ z ∈ rowSpan F xs ∧ c z = 0 :=
      projectRows_correct (linearOnSpace_of_linearMap c (rowSpan F xs)) le_rfl z
    have sep' (z : V) (hz : z ∈ rowSpan F ys) (hh : ∀ d ∈ cs, d z = 0) : z = 0 := by
      obtain ⟨hx,hc⟩ := (h z).mp hz
      exact sep z hx (by simpa [hc] using hh)
    intro z hz
    have hm : stripPivot c xs z ∈ rowSpan F ys := by
      rw [show ys = projectRows c xs from rfl, stripPivot_rows, rowSpan_map]
      exact Submodule.mem_map.mpr ⟨z,hz,rfl⟩
    exact ih ys sep' hm

variable {A : Type*} [Ring A] [Algebra F A]

namespace Coordinates

variable (a : Coordinates F A) {J : Ideal A} [J.IsTwoSided]
    (xs : List A) (hs : rowSpan F xs = J.restrictScalars F)

def representatives (hs : rowSpan F xs = J.restrictScalars F) : (A ⧸ J) →ₗ[F] A :=
  (J.restrictScalars F).liftQ (reduceRows xs a.tests)
    (hs ▸ reduceRows_zero xs a.tests (fun z _ => a.separates z))

theorem representatives_mk (x : A) :
    representatives a xs hs (Ideal.Quotient.mk J x) = reduceRows xs a.tests x := rfl

theorem representatives_right (x : A ⧸ J) :
    Ideal.Quotient.mk J (representatives a xs hs x) = x := by
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective x
  symm
  rw [representatives_mk, Ideal.Quotient.eq]
  have h := sub_reduceRows xs a.tests z
  rw [hs] at h
  exact h

theorem representatives_injective : Function.Injective (representatives a xs hs) :=
  Function.LeftInverse.injective (representatives_right a xs hs)

def quotient (hs : rowSpan F xs = J.restrictScalars F) : Coordinates F (A ⧸ J) where
  gens := a.gens.map (Ideal.Quotient.mkₐ F J).toLinearMap
  tests := a.tests.map fun c => c.comp (representatives a xs hs)
  spans := by
    rw [rowSpan_image, a.spans, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective F J)
  separates z h := by
    apply representatives_injective a xs hs
    rw [map_zero]
    exact a.separates _ (fun c hc => h _ (List.mem_map.mpr ⟨c,hc,rfl⟩))

theorem quotient_lengths : (quotient a xs hs).gens.length = a.gens.length ∧
    (quotient a xs hs).tests.length = a.tests.length :=
  by simp [quotient]

end Coordinates
end GI.FiniteAlgebra
