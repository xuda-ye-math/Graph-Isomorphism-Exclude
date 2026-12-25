module

public import GITheory.LogSquared.Dense.Orbit
public import Mathlib.LinearAlgebra.Dual.Lemmas

@[expose] public section

/-!
# The functionals with a full hyperplane of directions form a subspace
-/

set_option autoImplicit false
namespace GI.LogSquared.Dense
open Module
variable {F V I : Type} [Field F] [AddCommGroup V] [Module F V]
variable {G : Type} [Group G] (ρ : G →* V ≃ₗ[F] V)

def Full (f : V →ₗ[F] F) : Prop := ∀ v : V, f v = 0 → v ∈ directions ρ f

variable {ρ} {f k : V →ₗ[F] F}

theorem Full.zero : Full ρ 0 :=
  fun _ _ => ⟨rfl,fun c => ⟨1,fun w => by simp⟩⟩

theorem Full.smul (hf : Full ρ f) (a : F) : Full ρ (a • f) := by
  by_cases ha : a = 0
  · rw [ha,zero_smul]
    exact Full.zero
  intro v hv
  refine ⟨hv,fun c => ?_⟩
  have hx : f v = 0 := (mul_eq_zero.mp (show a*f v = 0 from hv)).resolve_left ha
  obtain ⟨g,hg⟩ := (hf v hx).2 (c*a)
  exact ⟨g,fun w => by rw [hg,LinearMap.smul_apply,smul_eq_mul,mul_assoc]⟩

theorem Full.pullback (hf : Full ρ f) (g : G) : Full ρ (pull ρ g f) := by
  intro v hv
  have h := conjugate ρ (hf (ρ g⁻¹ v) hv) g
  rwa [← mul_apply_eq_comp,← map_mul,mul_inv_cancel,map_one] at h

theorem Full.independent (hf : Full ρ f) (hk : Full ρ k) (y : V)
    (hy : f y = 0) (hn : k y ≠ 0) : Full ρ (f+k) := by
  obtain ⟨g,hg⟩ := (hf _ hy).2 (k y)⁻¹
  have he : pull ρ g⁻¹ k = f+k := by
    ext w
    rw [pull_apply,inv_inv,hg,map_add,map_smul,smul_eq_mul,mul_comm (k y)⁻¹,
      mul_assoc,inv_mul_cancel₀ hn,mul_one,LinearMap.add_apply,add_comm]
  rw [← he]
  exact hk.pullback _

theorem Full.add (hf : Full ρ f) (hk : Full ρ k) : Full ρ (f+k) := by
  by_cases ha : ∃ y : V, f y = 0 ∧ k y ≠ 0
  · obtain ⟨y,hy,hn⟩ := ha
    exact hf.independent hk y hy hn
  push Not at ha
  by_cases he : f+k = 0
  · rw [he]
    exact Full.zero
  intro v hv
  have hx : f v = 0 := by
    by_contra hn
    apply he
    ext w
    let t := f w / f v
    have hy : f (w - t • v) = 0 := by
      rw [map_sub,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
    have hz : (f+k) (w - t • v) = 0 := by rw [LinearMap.add_apply,hy,ha _ hy,zero_add]
    rwa [map_sub,map_smul,hv,smul_zero,sub_zero] at hz
  have hy := ha v hx
  refine ⟨hv,fun c => ?_⟩
  obtain ⟨g,hg⟩ := (hf _ hx).2 c
  obtain ⟨a,ha'⟩ := (hk _ hy).2 c
  refine ⟨a*g,fun w => ?_⟩
  rw [map_mul,mul_apply_eq_comp,hg,ha',map_add,map_smul,hy,smul_zero,add_zero,
    LinearMap.add_apply,mul_add,add_smul,add_assoc]

end GI.LogSquared.Dense
