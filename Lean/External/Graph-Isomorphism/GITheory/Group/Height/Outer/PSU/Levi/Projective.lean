module

public import GITheory.Group.Height.Outer.PSU.Normalize.Stabilizer
public import GITheory.Group.Simple.Factors

@[expose] public section

/-!
# The projective translation subgroup

All scalars in the cover die in a centerless quotient. Thus the
kernel of the normalized middle action has precisely the translation
image. In particular this image is normal in the root normalizer.
-/

namespace GI.Height.OuterBudget.Unitary.Levi

open Subgroup

variable {F ι T : Type*} [Field F] [StarRing F] [Fintype ι] [Group T]
    (q : SU ι F →* T) (hq : Function.Surjective q)

theorem scalar_central (g : SU ι F) (c : F) (he : ∀ v, g.val v = c • v) :
    g ∈ center (SU ι F) := by
  apply mem_center_iff.mpr
  intro h
  apply Subtype.ext
  apply LinearEquiv.ext
  intro v
  rw [mul_apply, mul_apply, he, he, map_smul]

variable [IsSimpleGroup T] [Group.IsPerfect T]

include hq in
theorem kills_scalar (g : SU ι F) (c : F) (he : ∀ v, g.val v = c • v) :
    q g = 1 := by
  have h : q g ∈ center T := by
    apply mem_center_iff.mpr
    intro t
    obtain ⟨a,rfl⟩ := hq t
    rw [← map_mul, ← map_mul, mem_center_iff.mp (scalar_central g c he) a]
  rwa [Simple.center_bot, mem_bot] at h

variable [Nonempty ι]

include hq in
theorem kernel_translation {g : parabolic ι F} (hg : representation g = 1) :
    q g.val ∈ translations q := by
  obtain ⟨x,z,h,he⟩ := kernel hg
  have hs : q (g.val * (shift x z h)⁻¹) = 1 := by
    apply kills_scalar q hq _ (front g.val)
    intro v
    rw [mul_apply, he, apply_inv]
  rw [map_mul, map_inv, mul_inv_eq_one] at hs
  exact ⟨x,z,h,hs.symm⟩

include hq in
theorem conjugate_translation {g : SU ι F} (hg : g ∈ parabolic ι F)
    {t : T} (ht : t ∈ translations q) : q g * t * (q g)⁻¹ ∈ translations q := by
  obtain ⟨x,z,h,rfl⟩ := (mem_translations q _).mp ht
  let a : parabolic ι F := ⟨g,hg⟩
  let b : parabolic ι F := ⟨shift x z h, shift_mem x z h⟩
  rw [← map_inv, ← map_mul, ← map_mul]
  apply kernel_translation q hq (g := a * b * a⁻¹)
  rw [map_mul, map_mul, map_inv, show representation b = 1 from shift_kernel x z h,
    mul_one, mul_inv_cancel]

include hq in
theorem normal_translations (hk : q.ker ≤ center (SU ι F)) {z : F} (hz : star z ≠ z) :
    normalizer (root q : Set T) ≤ normalizer (translations q : Set T) := by
  intro t ht
  obtain ⟨g,rfl⟩ := hq t
  have hg := of_normalizes q hk hz ht
  apply mem_normalizer_iff.mpr
  intro u
  refine ⟨conjugate_translation q hq hg, fun hu => ?_⟩
  have h := conjugate_translation q hq ((parabolic ι F).inv_mem hg) hu
  rwa [map_inv, inv_inv, mul_assoc, inv_mul_cancel_right, inv_mul_cancel_left] at h

end GI.Height.OuterBudget.Unitary.Levi
