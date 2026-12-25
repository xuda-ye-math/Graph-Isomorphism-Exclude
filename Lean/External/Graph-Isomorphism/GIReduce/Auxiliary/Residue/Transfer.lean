module

public import GIReduce.Auxiliary.Residue.Radical

@[expose] public section

/-!
# Computing both marked spaces from a single radical basis

The identity comparison in the certificate maps the first radical
onto the second. Its forward map is already available on the computed
coordinates, so we do not need a second radical calculation.
-/

noncomputable section

namespace GI.Auxiliary.Residue.Radical

open Module GI.FiniteAlgebra

variable {F : Type*} [Field F]
variable {W X : Type*} [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]
variable (T : Subalgebra F (End F W)) (U : Subalgebra F (End F X))

variable {T U} {n : ℕ} (x : Basis (Fin n) F X) (ls : List T)

def output (f : T →ₗ[F] End F X) := (ls ×ˢ List.finRange n).map fun z => f z.1 (x z.2)

theorem output_length (f : T →ₗ[F] End F X) : (output x ls f).length = ls.length*n := by
  simp only [output,List.length_map,List.length_product,List.length_finRange]

theorem image_basis (u : T ≃ₐ[F] U)
    (h : rowSpan F ls = (Ring.jacobson T).restrictScalars F) :
    rowSpan F (ls.map u) = (Ring.jacobson U).restrictScalars F := by
  have he := Coordinates.rowSpan_image u.toLinearMap ls
  rw [h] at he
  refine he.trans ?_
  ext z
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact radical_image u.toRingEquiv ht
  · intro hz
    exact ⟨u.symm z,radical_image u.symm.toRingEquiv hz,u.apply_symm_apply z⟩

theorem output_span (f : T →ₗ[F] End F X) (u : T ≃ₐ[F] U)
    (hu : ∀ t, (u t).val = f t)
    (h : rowSpan F ls = (Ring.jacobson T).restrictScalars F) :
    rowSpan F (output x ls f) = space U := by
  rw [← image_span U x (image_basis ls u h)]
  unfold rowSpan
  congr 1
  ext v
  constructor
  · intro hv
    obtain ⟨⟨a,i⟩,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨ha,hi⟩ := List.mem_product.mp hm
    exact List.mem_map.mpr ⟨(u a,i),List.mem_product.mpr ⟨List.mem_map_of_mem ha,hi⟩,
      LinearMap.congr_fun (hu a) _⟩
  · intro hv
    obtain ⟨⟨a,i⟩,hm,rfl⟩ := List.mem_map.mp hv
    obtain ⟨ha,hi⟩ := List.mem_product.mp hm
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
    exact List.mem_map.mpr ⟨(t,i),List.mem_product.mpr ⟨ht,hi⟩,
      (LinearMap.congr_fun (hu t) _).symm⟩

theorem zero {A : Type*} [Ring A] [Algebra F A] [DecidableEq A] (ls : List A)
    (h : rowSpan F ls = (Ring.jacobson A).restrictScalars F) :
    ls.all (fun t => decide (t = 0)) = true ↔ Ring.jacobson A = ⊥ := by
  simp only [List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro hz
    have ht : rowSpan F ls ≤ ⊥ := Submodule.span_le.mpr fun a ha => hz a ha
    exact eq_bot_iff.mpr fun _ ha => ht (h.ge ha)
  · intro he a ha
    exact he.le (h.le (row_mem ha))

end GI.Auxiliary.Residue.Radical
