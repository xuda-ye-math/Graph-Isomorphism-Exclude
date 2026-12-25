module

public import GIReduce.Vector.Affine.Frame
public import GIReduce.Algebra.Finite.Cost.Rows.Solve

@[expose] public section

/-!
# Product coordinates for a system of vector equations

One copy of the given probe list per equation suffices. Neither
the echelon computation nor the final scan uses the spanning list
of the output space.
-/

namespace GI.Vector.Affine

open GI.FiniteAlgebra

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (a : Coordinates F V) (n : ℕ)

def single (i : Fin n) := LinearMap.single F (fun _ : Fin n => V) i

def productGens : List (Fin n → V) :=
  (List.finRange n).flatMap fun i => a.gens.map (single (F := F) n i)

theorem productGens_spans : rowSpan F (productGens a n) = ⊤ := by
  apply top_unique
  intro z _
  rw [← Finset.univ_sum_single z]
  apply Submodule.sum_mem
  intro i _
  have h : (rowSpan F a.gens).map (single n i) ≤ rowSpan F (productGens a n) := by
    rw [← Coordinates.rowSpan_image]
    refine Submodule.span_le.mpr ?_
    exact fun _ hm => row_mem (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,hm⟩)
  rw [a.spans] at h
  exact h ⟨z i,Submodule.mem_top,rfl⟩

def product : Coordinates F (Fin n → V) where
  gens := productGens a n
  tests := (List.finRange n).flatMap fun i =>
    a.tests.map fun c => c.comp (LinearMap.proj (φ := fun _ : Fin n => V) i)
  spans := productGens_spans a n
  separates z hz := by
    funext i
    apply a.separates
    intro c hc
    exact hz _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨c,hc,rfl⟩⟩)

theorem product_tests : (product a n).tests.length = n * a.tests.length := by
  simp [product,List.length_flatMap]

end GI.Vector.Affine
