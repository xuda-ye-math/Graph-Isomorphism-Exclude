module

public import GIE.Vectors.Average

@[expose] public section

/-! # A polynomial list of operators spanning all maps into a given subspace -/

namespace GIE.Vectors

open GI GI.FiniteAlgebra Module

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
  (a : Coordinates K V) (l : List V)

def arrows : List (End K V) := (a.tests ×ˢ l).map fun z => z.1.smulRight z.2

variable [FiniteDimensional K V]

theorem arrow_mem (c : V →ₗ[K] K) {v : V} (hv : v ∈ rowSpan K l) :
    c.smulRight v ∈ rowSpan K (arrows a l) := by
  let U := rowSpan K (arrows a l)
  let r : (V →ₗ[K] K) →ₗ[K] V →ₗ[K] End K V := LinearMap.smulRightₗ
  have h : rowSpan K a.tests ≤ U.comap (r.flip v) := by
    refine Submodule.span_le.mpr ?_
    intro d hd
    have h' : rowSpan K l ≤ U.comap (r d) := by
      apply Submodule.span_le.mpr
      exact fun y hy => row_mem (List.mem_map.mpr ⟨(d,y),List.mem_product.mpr ⟨hd,hy⟩,rfl⟩)
    exact h' hv
  rw [a.probes_span] at h
  exact h (Submodule.mem_top (x := c))

theorem arrows_iff (T : End K V) :
    T ∈ rowSpan K (arrows a l) ↔ ∀ v, T v ∈ rowSpan K l := by
  constructor
  · intro h v
    have he : rowSpan K (arrows a l) ≤ (rowSpan K l).comap (LinearMap.applyₗ v) := by
      apply Submodule.span_le.mpr
      intro f hf
      obtain ⟨⟨c,x⟩,hx,rfl⟩ := List.mem_map.mp hf
      exact Submodule.smul_mem _ (c v) (row_mem (List.mem_product.mp hx).2)
    exact he h
  · intro h
    let b := Module.finBasis K V
    have e : T = ∑ i, (b.coord i).smulRight (T (b i)) := by
      ext v
      rw [LinearMap.sum_apply]
      simpa only [map_sum,map_smul,LinearMap.smulRight_apply,Basis.coord_apply] using
        (congrArg T (b.sum_repr v)).symm
    rw [e]
    exact Submodule.sum_mem _ fun i _ => arrow_mem a l _ (h _)

end GIE.Vectors
