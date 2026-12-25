module

public import GITheory.Group.Height.Outer.Orthogonal.Recognize.Fixed
public import GITheory.Group.Height.Outer.Orthogonal.Axis.Transitive

@[expose] public section

/-!
# Shears in arbitrary singular directions

The coordinate formula is independent of adding a multiple of the
axis to the translation parameter. Rescaling and transporting the
coordinate shear realizes the intrinsic formula on every singular
axis in the derived group.
-/

namespace GI.Height.OuterBudget.Quad.Recognize

open QuadraticMap

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
  {Q : QuadraticForm F V} {A B C : Submodule F V}

variable {G : Subgroup (V ≃ₗ[F] V)} {g : G} {e u : V}

def Slide (Q : QuadraticForm F V) (g : G) (e u : V) : Prop :=
  ∀ x, g.val x = x + polar Q e x • u - (polar Q u x + polar Q e x * Q u) • e

theorem Slide.rescale {c : F} (h : Slide Q g e (c • u)) : Slide Q g (c • e) u := by
  intro x
  rw [h x,polar_smul_left,polar_smul_left,QuadraticMap.map_smul Q,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,smul_smul,smul_smul,mul_comm _ c]
  congr 2
  ring

theorem Slide.conjugate (h : Slide Q g e u) (hp : Respects Q G) (k : G) :
    Slide Q (k*g*k⁻¹) (k.val e) (k.val u) := by
  intro x
  obtain ⟨y,rfl⟩ := k.val.surjective x
  change k.val (g.val (k.val.symm (k.val y))) = _
  rw [k.val.symm_apply_apply,h y,map_sub,map_add,map_smul,map_smul,hp.pair,hp.pair,hp k]

open GI.Orthogonal
variable {Z : Type*} [AddCommGroup Z] [Module F Z] [Finite F] [Finite Z]
    {R : QuadraticForm F Z} (hr : Regular R)

theorem first_slide (v : Model F Z) (hv : polar (modelQ R) (left F Z) v = 0) :
    Slide (modelQ R) (shift hr v.2) (left F Z) v := by
  rw [left_pair] at hv
  intro x
  rw [shift_apply,left_pair,modelQ_polar,modelQ_apply]
  simp [move,left,form,hv,polar_comm R x.2 v.2,Prod.ext_iff]
  ring

include hr in
theorem exists_slide (e u : Model F Z) (he : modelQ R e = 0)
    (hu : polar (modelQ R) e u = 0) : ∃ g : Omega R, Slide (modelQ R) g e u := by
  by_cases hn : e = 0
  · exact ⟨1,fun x => by simp [hn]⟩
  obtain ⟨k,c,hc,hk⟩ := transitive hr e hn he
  let v := k.val.symm u
  have hkv : k.val v = u := k.val.apply_symm_apply _
  have hp := polar_preserve k (left F Z) v
  have hv : polar (modelQ R) (left F Z) v = 0 := by
    rw [hk,polar_smul_left,smul_eq_mul,← hkv,hp] at hu
    exact (mul_eq_zero.mp hu).resolve_left hc
  have hs := (first_slide hr (c • v) (by rw [polar_smul_right,hv,smul_zero])).rescale
  have ht := hs.conjugate (respects R) k
  rw [map_smul,hkv,← hk] at ht
  exact ⟨_,ht⟩

end GI.Height.OuterBudget.Quad.Recognize
