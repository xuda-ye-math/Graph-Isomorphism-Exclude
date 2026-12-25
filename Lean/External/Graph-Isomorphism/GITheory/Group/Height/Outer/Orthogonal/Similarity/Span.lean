module

public import GITheory.Group.Height.Outer.Orthogonal.Levi.Model

@[expose] public section

/-!
# Spanning by isotropic vectors

Any nonsingular finite quadratic space of dimension at least three
contains a hyperbolic plane. Its two axes and affine isotropic points
span the space. This also controls the complementary summand in the
small-field case of the similarity theorem.
-/

namespace GI.Height.OuterBudget.Quad.Cone

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
  {R : QuadraticForm F Z}

theorem span [Finite F] [Finite Z] (hr : R.radical = ⊥) (hd : 3 ≤ Module.finrank F Z)
    (W : Submodule F Z) (hw : ∀ x, R x = 0 → x ∈ W) : W = ⊤ := by
  obtain ⟨P⟩ := GI.Orthogonal.plane hr hd
  have hm (x : Model F P.rest) (hx : form P.tail x = 0) :
      x ∈ W.comap P.coords.toLinearMap := hw _ ((P.value x).trans hx)
  have ht := Levi.span_axes P.tail (W.comap P.coords.toLinearMap)
    (hm _ (by simp [form,left])) (hm _ (by simp [form,right])) (fun z => hm _ (form_point _ _))
  apply top_unique
  intro x _
  obtain ⟨x,rfl⟩ := P.coords.surjective x
  exact show x ∈ W.comap P.coords.toLinearMap by rw [ht]; trivial

variable {A : Z ≃+ Z} {σ : RingAut F}

theorem isotropic_pair (h : ∀ x, R (A x) = 0 ↔ R x = 0) {u z : Z}
    (hu : R u = 0) (hz : R z = 0) (hp : polar R u z = 0) :
    polar R (A u) (A z) = 0 := by
  have hs : R (u + z) = 0 := by rw [QuadraticMap.map_add R,hu,hz,hp,add_zero,add_zero]
  rw [polar,← _root_.map_add,(h _).mpr hs,(h _).mpr hu,(h _).mpr hz,sub_zero,sub_zero]

theorem complement [Finite F] [Finite Z] (hr : R.radical = ⊥) (hd : 5 ≤ Module.finrank F Z)
    (P : Plane R) (hA : ∀ (a : F) (x : Z), A (a • x) = σ a • A x)
    (h : ∀ x, R (A x) = 0 ↔ R x = 0) {u : Z} (hu : R u = 0)
    (hp : ∀ z : P.rest, polar R u z.val = 0) (z : P.rest) :
    polar R (A u) (A z.val) = 0 := by
  let W : Submodule F P.rest :=
    { carrier := {w | polar R (A u) (A w.val) = 0}
      zero_mem' := by simp [polar]
      add_mem' := by
        intro x y hx hy
        change polar R (A u) (A (x.val + y.val)) = 0
        rw [_root_.map_add,polar_add_right,hx,hy,add_zero]
      smul_mem' := by
        intro c x hx
        change polar R (A u) (A (c • x.val)) = 0
        rw [hA,polar_smul_right,hx,smul_zero] }
  have ht : W = ⊤ := span (P.radical hr) (by have := P.dimension; omega) W
    (fun x hx => isotropic_pair h hu hx (hp x))
  exact show z ∈ W by rw [ht]; trivial

end GI.Height.OuterBudget.Quad.Cone
