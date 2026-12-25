module

public import GIReduce.Algebra.Finite.ExtensionRows

@[expose] public section

/-!
# Coordinates on a split quotient from an ambient projector

For `q : U → W` and a section `s`, take the images of the ambient basis
as spanning columns. Test a quotient vector by the entries of its
section. The resulting rectangular measurements are the columns of
`s q`. In particular no matrix for `q` or `s` separately is needed.
-/

noncomputable section

namespace GI.FiniteAlgebra

open Module

structure SplitColumns (K U W R : Type) [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] where
  basis : Basis R K U
  order : List R
  full : ∀ i, i ∈ order
  q : U →ₗ[K] W
  inc : W →ₗ[K] U
  same : ∀ w, q (inc w) = w

namespace SplitColumns

variable {K U W R : Type} [Field K] [AddCommGroup U] [Module K U]
    [AddCommGroup W] [Module K W] (C : SplitColumns K U W R)

def test (i : R) := (C.basis.coord i).comp C.inc

def image (i : R) := C.q (C.basis i)

theorem spans : rowSpan K (C.order.map C.image) = ⊤ := by
  have g : rowSpan K (C.order.map C.basis) = ⊤ := by
    rw [rowSpan,← C.basis.span_eq]
    congr 1
    ext x
    simp [Set.mem_range,C.full]
  have h : C.order.map C.image = (C.order.map C.basis).map C.q := by
    rw [List.map_map]
    rfl
  rw [h,Coordinates.rowSpan_image,g,Submodule.map_top]
  exact LinearMap.range_eq_top.mpr fun w => ⟨C.inc w,C.same w⟩

def coords : Coordinates K W where
  gens := C.order.map C.image
  tests := C.order.map C.test
  spans := C.spans
  separates w h := by
    have e : C.inc w = 0 := C.basis.ext_elem fun i => by
      rw [map_zero,Finsupp.zero_apply]
      exact h _ (List.mem_map.mpr ⟨i,C.full i,rfl⟩)
    rw [← C.same w,e,map_zero]

abbrev block : End K U := C.inc.comp C.q

abbrev size := (ExtensionRows.select K C.coords.gens).length

abbrev quotientBasis : Basis (Fin C.size) K W := ExtensionRows.basis K C.coords

theorem entry [Fintype R] [DecidableEq R] (i j : R) :
    C.test i (C.image j) = LinearMap.toMatrixAlgEquiv C.basis C.block i j := by
  rw [LinearMap.toMatrixAlgEquiv_apply]
  rfl

theorem project (v : U) : C.inc (C.q v) = C.block v := rfl

theorem fixed (w : W) : C.block (C.inc w) = C.inc w :=
  congrArg C.inc (C.same w)

end SplitColumns
end GI.FiniteAlgebra
