module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Block

@[expose] public section

/-!
# The complementary isometries act irreducibly in split coordinates

Taking two successive shear differences leaves a multiple of one
hyperbolic axis. Exchanging the axes and translating the second
one produces a spanning set. This includes the binary field.
-/

namespace GI.Height.OuterBudget.Quad.Levi

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
    (R : QuadraticForm F Z)

def difference (u : Z) (x : Model F Z) := shear R u 1 x - x

theorem twice (u v : Z) (x : Model F Z) :
    difference R v (difference R u x) =
      (-(x.1.2 * polar R u v)) • left F Z := by
  refine Prod.ext (Prod.ext ?_ ?_) ?_ <;>
    simp [difference, shear_apply, move, left, polar_smul_left]

theorem nonzero_pair [Nontrivial Z] (hr : R.polarBilin.Nondegenerate) :
    ∃ u v, polar R u v ≠ 0 := by
  obtain ⟨u,hu⟩ := exists_ne (0 : Z)
  by_contra! h
  exact hu (hr.1 u (fun v => (polarBilin_apply_apply _ _ _).trans (h u v)))

theorem span_axes (W : Submodule F (Model F Z)) (hl : left F Z ∈ W)
    (hr : right F Z ∈ W) (hp : ∀ z, point R z ∈ W) : W = ⊤ := by
  have hm (z : Z) : ((0,0),z) ∈ W := by
    have h := W.add_mem (W.sub_mem (hp z) hr) (W.smul_mem (R z) hl)
    simpa [point, left, right] using h
  apply top_unique
  rintro ⟨⟨a,b⟩,x⟩ _
  simpa [left, right] using W.add_mem (W.add_mem (W.smul_mem a hl) (W.smul_mem b hr)) (hm x)

theorem model_irreducible [Nontrivial Z] (hr : R.polarBilin.Nondegenerate)
    (W : Submodule F (Model F Z))
    (hw : ∀ g : Model F Z ≃ₗ[F] Model F Z, g ∈ group (form R) → ∀ x ∈ W, g x ∈ W) :
    W = ⊥ ∨ W = ⊤ := by
  have hd (u : Z) {x : Model F Z} (hx : x ∈ W) : difference R u x ∈ W :=
    W.sub_mem (hw _ (shear_mem R u 1) _ hx) hx
  by_cases he : ∃ x ∈ W, x.1.2 ≠ 0
  · right
    obtain ⟨x,hx,hne⟩ := he
    obtain ⟨u,v,hp⟩ := nonzero_pair R hr
    have hl := hd v (hd u hx)
    rw [twice, W.smul_mem_iff (neg_ne_zero.mpr (mul_ne_zero hne hp))] at hl
    have hb : right F Z ∈ W := hw _ (exchange_mem R) _ hl
    refine span_axes R W hl hb (fun z => ?_)
    rw [← shear_right]
    exact hw _ (shear_mem R z 1) _ hb
  left
  push Not at he
  have hl (x : Model F Z) (hx : x ∈ W) : x.1.1 = 0 :=
    he _ (hw _ (exchange_mem R) _ hx)
  apply (Submodule.eq_bot_iff _).mpr
  intro x hx
  refine Prod.ext (Prod.ext (hl x hx) (he x hx)) (hr.1 x.2 ?_)
  intro u
  have h := hl _ (hd u hx)
  simpa [difference, shear_apply, move, he x hx] using h

end GI.Height.OuterBudget.Quad.Levi
