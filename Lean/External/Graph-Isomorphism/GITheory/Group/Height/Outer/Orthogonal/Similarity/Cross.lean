module

public import GITheory.Group.Height.Outer.Orthogonal.Similarity.Expansion
public import GITheory.Group.Height.Outer.Orthogonal.Similarity.Roots

@[expose] public section

/-!
# Orthogonality to the image axes

With at least three nonzero field elements, the quadratic test on the
nonzero scalar multiples of a complementary vector determines the
cross terms. In dimension at least five, isotropic spanning works over
every field. The test at one then determines the whole tail form.
-/

namespace GI.Height.OuterBudget.Quad.Cone

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
  {R : QuadraticForm F Z} {A : Z ≃+ Z} {σ : RingAut F}
  [Finite F] [Finite Z]

theorem cross (hr : R.radical = ⊥) (P : Plane R)
    (hs : 3 < Nat.card F ∨ 5 ≤ Module.finrank F Z)
    (hA : ∀ (a : F) (x : Z), A (a • x) = σ a • A x)
    (h : ∀ x, R (A x) = 0 ↔ R x = 0) (z : P.rest) :
    polar R (A P.u) (A z.val) = 0 ∧ polar R (A P.v) (A z.val) = 0 := by
  have hp (w : P.rest) := (P.mem_rest _).mp w.property
  rcases hs with hf|hd
  · by_cases hz : R z.val = 0
    · exact ⟨isotropic_pair h P.left hz (hp z).1,isotropic_pair h P.right hz (hp z).2⟩
    obtain ⟨hv,_,hu⟩ := roots hf (polynomial P hA h z)
    exact ⟨hu,(mul_eq_zero.mp hv).resolve_left (neg_ne_zero.mpr
      ((map_ne_zero_iff _ σ.injective).mpr hz))⟩
  exact ⟨complement hr hd P hA h P.left (fun w => (hp w).1) z,
    complement hr hd P hA h P.right (fun w => (hp w).2) z⟩

theorem multiplier (hr : R.radical = ⊥) (P : Plane R)
    (hs : 3 < Nat.card F ∨ 5 ≤ Module.finrank F Z)
    (hA : ∀ (a : F) (x : Z), A (a • x) = σ a • A x)
    (h : ∀ x, R (A x) = 0 ↔ R x = 0) (x : Z) :
    R (A x) = polar R (A P.u) (A P.v) * σ (R x) := by
  obtain ⟨⟨⟨a,b⟩,z⟩,rfl⟩ := P.coords.surjective x
  obtain ⟨hu,hv⟩ := cross hr P hs hA h z
  have ht := test P hA h z
  rw [hu,hv,mul_zero,zero_add,add_zero,sub_eq_zero] at ht
  rw [expansion P hA h,P.value,hu,hv,ht,_root_.map_add σ,map_mul]
  change σ a * σ b * _ + _ + _ + _ = _ * (σ a * σ b + σ (R z.val))
  ring

end GI.Height.OuterBudget.Quad.Cone
