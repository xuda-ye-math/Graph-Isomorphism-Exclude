module

public import GIReduce.Bound.LogSquared.Layers.Trace

@[expose] public section

/-!
# Summing additive charges along the structural trace

The estimates count occurrences, including repeated jobs. Projection
and restoration costs can be substituted into the same inequalities
as the actual masses of the upper frames.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Faithful.Ordinary.Frame

open GI.LogSquared.Affine

open GI.Faithful.Inflated GI.Faithful.Ordinary.Elementary

variable {d : ℕ} {j : Internal d} (F : Frame j) (ht : F.Exact) (hd : 5 ≤ d)
    (fee : ℕ)

theorem rawLate_sum (f : F.RawLateAnswers ht hd) (g : F.RawLateJob ht hd → ℕ)
    {u r v : ℕ} (hu : g (.layer .upper) ≤ u)
    (hr : ∀ w, g (.layer (.rows w)) ≤ r) (hv : ∀ w y, g (.layer (.paired w y)) ≤ v)
    (he : ∀ q, g (.affine q) = 0) :
    (((F.rawLate ht hd fee).requests f).map g).sum ≤ u+r+v := by
  rw [F.rawLate_requests,List.map_append,List.sum_append,List.map_map,List.map_map]
  have h0 : ((F.rawAffineTrace ht hd fee f).map (g ∘ RawLateJob.affine)).sum = 0 := by
    simp [Function.comp_def,he]
  rw [h0,add_zero]
  rcases F.rawLate_shape ht hd fee f with h | ⟨w,h|⟨y,h⟩⟩
  · simp only [h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Function.comp_apply]
    omega
  · have := hr w
    simp only [h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Function.comp_apply]
    omega
  have := hr w
  have := hv w y
  simp only [h,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Function.comp_apply]
  omega

theorem rawLayers_sum (f : F.RawServices ht hd) (g : F.RawRemaining ht hd → ℕ)
    {u r v : ℕ}
    (hu : (((F.rawLate ht hd fee).requests (F.rawDirectService ht hd f)).map
      (fun q => g (.direct q))).sum ≤ u)
    (hr : ∀ w, g (.rows w) ≤ r)
    (hv : ∀ z, ((((F.originalFrame z).rawLate (F.original_top ht z) hd fee).requests
      (F.rawDoubleService ht hd f z)).map (fun q => g (.double z q))).sum ≤ v) :
    (((F.rawLayers ht hd fee).requests f).map g).sum ≤ u+r+v := by
  have h₁ : ((F.rawDirectVisits ht hd fee f).map g).sum ≤ u := by
    rw [rawDirectVisits,List.map_map]
    exact hu
  have h₂ (z) : ((F.rawDoubleVisits ht hd fee f z).map g).sum ≤ v := by
    rw [rawDoubleVisits,List.map_map]
    exact hv z
  rcases F.rawLayers_shape ht hd fee f with h | ⟨w,h|⟨z,h⟩⟩
  · rw [h]
    omega
  · have := hr w
    rw [h,List.map_append,List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    omega
  have := hr w
  have := h₂ z
  rw [h,List.map_append,List.sum_append,List.map_cons,List.sum_cons]
  omega

theorem rawLate_length (f : F.RawLateAnswers ht hd) :
    ((F.rawLate ht hd fee).requests f).length ≤ 3+2*F.taskMass := by
  apply (F.rawLate_count ht hd fee f).trans
  apply Nat.add_le_add_left
  have hp : 0 < (d+2+Nat.clog 2 (j.single hd).measure)^0 := by positivity
  exact (Nat.le_mul_of_pos_right _ hp).trans
    ((F.rawAffine_count ht hd fee f).trans F.abelian_log)

theorem rawLayers_length (f : F.RawServices ht hd) :
    ((F.rawLayers ht hd fee).requests f).length ≤ 7+6*F.taskMass := by
  have h₁ : (F.rawDirectVisits ht hd fee f).length ≤ 3+2*F.taskMass := by
    rw [rawDirectVisits,List.length_map]
    exact F.rawLate_length ht hd fee _
  have h₂ (z) : (F.rawDoubleVisits ht hd fee f z).length ≤ 3+4*F.taskMass := by
    rw [rawDoubleVisits,List.length_map]
    apply ((F.originalFrame z).rawLate_length (F.original_top ht z) hd fee _).trans
    have := F.original_mass_le z
    omega
  rcases F.rawLayers_shape ht hd fee f with h | ⟨w,h|⟨z,h⟩⟩
  · rw [h]
    omega
  · rw [h,List.length_append,List.length_singleton]
    omega
  have := h₂ z
  rw [h,List.length_append,List.length_cons]
  omega

end GI.Faithful.Ordinary.Frame
end
