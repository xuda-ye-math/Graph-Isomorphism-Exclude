module

public import GITheory.Group.Height.Outer.PSp.Geometry.Chart
public import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Projective coordinate comparisons

The map on zero sets determines which coefficients vanish in each
transported linear equation. A two-coordinate equation therefore stays
a two-coordinate equation with a new ratio.
-/

namespace GI.Height.OuterBudget.Symp.Chart

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι]
    {f : (ι → F) → (ι → F)}

theorem supported (ψ : (ι → F) →ₗ[F] F) (s : Finset ι)
    (hs : ∀ i ∉ s, ψ (Pi.single i 1) = 0) (x : ι → F) :
    ψ x = ∑ i ∈ s, x i * ψ (Pi.single i 1) := by
  have he : x = ∑ i, x i • Pi.single i (1 : F) := by
    funext j
    rw [Finset.sum_apply,Finset.sum_eq_single j]
    · simp
    · intro i _ hi
      simp [Ne.symm hi]
    simp
  calc
    ψ x = ψ (∑ i, x i • Pi.single i (1 : F)) := congrArg ψ he
    _ = ∑ i, x i * ψ (Pi.single i (1 : F)) := by simp [map_sum]
    _ = _ := (Finset.sum_subset (Finset.subset_univ _)
      (fun i _ hi => by rw [hs i hi,mul_zero])).symm

variable (h : Chart f)

include h

omit [Fintype ι] in
theorem map_plane (φ : (ι → F) →ₗ[F] F) :
    ∃ ψ : (ι → F) →ₗ[F] F,
      (∀ x, ψ (f x) = 0 ↔ φ x = 0) ∧
      (∀ i : ι, ψ (Pi.single i 1) = 0 ↔ φ (Pi.single i 1) = 0) := by
  obtain ⟨ψ,hψ⟩ := h.planes φ
  refine ⟨ψ,hψ,fun i => ?_⟩
  obtain ⟨a,ha,he⟩ := h.line_at i
  rw [← hψ,he,map_smul,smul_eq_mul,mul_eq_zero,or_iff_right ha]

theorem ratio {i j : ι} (hij : i ≠ j) (a : F) :
    ∃ b : F, ∀ x, f x j = b * f x i ↔ x j = a * x i := by
  let φ : (ι → F) →ₗ[F] F := LinearMap.proj j - a • LinearMap.proj i
  obtain ⟨ψ,hψ,hv⟩ := h.map_plane φ
  have h0 : ψ (Pi.single j 1) ≠ 0 := by
    rw [Ne,hv]
    simp [φ,hij]
  have hs : ∀ k ∉ ({i,j} : Finset ι), ψ (Pi.single k 1) = 0 := by
    intro k hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    rw [hv]
    simp [φ,Ne.symm hk.1,Ne.symm hk.2]
  refine ⟨-ψ (Pi.single i 1) / ψ (Pi.single j 1),fun x => ?_⟩
  have he := hψ x
  rw [supported ψ _ hs,Finset.sum_pair hij] at he
  simp only [φ,LinearMap.sub_apply,LinearMap.proj_apply,LinearMap.smul_apply,smul_eq_mul,
    sub_eq_zero] at he
  rw [← he,div_mul_eq_mul_div,eq_div_iff h0,neg_mul,mul_comm (ψ _),add_eq_zero_iff_eq_neg']

theorem same (x : ι → F) (i j : ι) : f x i = f x j ↔ x i = x j := by
  by_cases he : j = i
  · subst i
    simp
  obtain ⟨b,hb⟩ := h.ratio he 1
  have hb1 := (hb 1).mpr (by simp)
  rw [h.ones,Pi.one_apply,Pi.one_apply,mul_one] at hb1
  simpa only [← hb1,one_mul] using hb x

end GI.Height.OuterBudget.Symp.Chart
