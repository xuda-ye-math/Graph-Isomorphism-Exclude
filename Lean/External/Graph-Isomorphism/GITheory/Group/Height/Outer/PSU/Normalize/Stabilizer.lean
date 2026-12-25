module

public import GITheory.Group.Height.Outer.PSU.Normalize.Axis

@[expose] public section

/-!
# Axis preservation and projective conjugation

An element preserving the axis multiplies each root parameter by
the norm of its scalar on the axis. This identifies the normalizer
and provides the two implications needed to recognize opposite roots.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

open Subgroup

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]

theorem norm_admissible (c : F) {u : F} (hu : Admissible (0 : ι → F) u) :
    Admissible (0 : ι → F) (c * star c * u) := by
  have hs : star u = -u := eq_neg_of_add_eq_zero_right (by simpa [Admissible] using hu)
  simp only [Admissible, zero_B, neg_zero, star_mul, star_star, hs]
  ring

theorem root_formula {g : SU ι F} (hg : g ∈ parabolic ι F)
    {u : F} (hu : Admissible (0 : ι → F) u) :
    g * shift 0 u hu * g⁻¹ =
      shift 0 (back g * star (back g) * u) (norm_admissible (back g) hu) := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  simp only [mul_apply, Recognize.root_action, map_add, map_smul]
  change g.val v + (u * v.1) • g.val (e ι F) =
    g.val v + (back g * star (back g) * u * (g.val v).1) • e ι F
  rw [ray hg, smul_smul]
  congr 2
  rw [← pair hg v]
  ring

variable (q : SU ι F →* T)

theorem conjugate_mem {g : SU ι F} (hg : g ∈ parabolic ι F)
    {t : T} (ht : t ∈ root q) : q g * t * (q g)⁻¹ ∈ root q := by
  obtain ⟨u,hu,rfl⟩ := (mem_root q t).mp ht
  rw [← map_inv, ← map_mul, ← map_mul, root_formula hg]
  exact ⟨_, _, rfl⟩

theorem normalizes {g : SU ι F} (hg : g ∈ parabolic ι F) :
    q g ∈ normalizer (root q) := by
  apply mem_normalizer_iff.mpr
  intro t
  refine ⟨conjugate_mem q hg, fun ht => ?_⟩
  have h := conjugate_mem q ((parabolic ι F).inv_mem hg) ht
  rwa [map_inv, inv_inv, mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left] at h

theorem mem_normalizer (hk : q.ker ≤ center (SU ι F)) {z : F} (hz : star z ≠ z)
    (g : SU ι F) : q g ∈ normalizer (root q) ↔ g ∈ parabolic ι F :=
  ⟨of_normalizes q hk hz, normalizes q⟩

theorem translations_le : translations q ≤ normalizer (root q) := by
  rintro _ ⟨x,z,h,rfl⟩
  exact normalizes q (shift_mem x z h)

end GI.Height.OuterBudget.Unitary.Levi
