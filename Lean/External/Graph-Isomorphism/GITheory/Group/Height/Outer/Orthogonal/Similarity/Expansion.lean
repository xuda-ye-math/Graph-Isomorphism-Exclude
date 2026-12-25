module

public import GITheory.Group.Height.Outer.Orthogonal.Similarity.Span

@[expose] public section

/-!
# The image quadratic form on a hyperbolic plane and its complement

The polar product of the two image axes is nonzero since the sum of
the original axes has quadratic value one. This scalar is the only
possible similarity multiplier.
-/

namespace GI.Height.OuterBudget.Quad.Cone

open GI.Orthogonal QuadraticMap

variable {F Z : Type*} [Field F] [AddCommGroup Z] [Module F Z]
  {R : QuadraticForm F Z} {A : Z ≃+ Z} {σ : RingAut F}

theorem multiplier_ne (P : Plane R) (h : ∀ x, R (A x) = 0 ↔ R x = 0) :
    polar R (A P.u) (A P.v) ≠ 0 := by
  intro he
  have hs : R (P.u + P.v) = 0 := (h _).mp (by
    rw [_root_.map_add,QuadraticMap.map_add R,(h _).mpr P.left,(h _).mpr P.right,he,
      add_zero,add_zero])
  rw [QuadraticMap.map_add R,P.left,P.right,P.dual,zero_add,zero_add] at hs
  exact one_ne_zero hs

theorem expansion (P : Plane R)
    (hA : ∀ (a : F) (x : Z), A (a • x) = σ a • A x)
    (h : ∀ x, R (A x) = 0 ↔ R x = 0) (a b : F) (z : P.rest) :
    R (A (P.coords ((a,b),z))) =
      σ a * σ b * polar R (A P.u) (A P.v) + R (A z.val) +
      σ a * polar R (A P.u) (A z.val) + σ b * polar R (A P.v) (A z.val) := by
  change R (A (a • P.u + b • P.v + z.val)) = _
  rw [_root_.map_add A,_root_.map_add A,hA,hA,QuadraticMap.map_add R,QuadraticMap.map_add R]
  simp only [QuadraticMap.map_smul,(h _).mpr P.left,(h _).mpr P.right,polar_add_left,
    polar_smul_left,polar_smul_right,smul_eq_mul]
  ring

theorem test (P : Plane R)
    (hA : ∀ (a : F) (x : Z), A (a • x) = σ a • A x)
    (h : ∀ x, R (A x) = 0 ↔ R x = 0) (z : P.rest) :
    -(σ (R z.val)) * polar R (A P.v) (A z.val) +
      (R (A z.val) - polar R (A P.u) (A P.v) * σ (R z.val)) +
      polar R (A P.u) (A z.val) = 0 := by
  have hz : R (P.coords ((1,-R z.val),z)) = 0 := by
    rw [P.value]
    change 1 * -R z.val + R z.val = 0
    ring
  have he := (h _).mpr hz
  rw [expansion P hA h,map_one,map_neg] at he
  linear_combination he

theorem polynomial (P : Plane R)
    (hA : ∀ (a : F) (x : Z), A (a • x) = σ a • A x)
    (h : ∀ x, R (A x) = 0 ↔ R x = 0) (z : P.rest) (t : F) (ht : t ≠ 0) :
    (-(σ (R z.val)) * polar R (A P.v) (A z.val)) * t^2 +
      (R (A z.val) - polar R (A P.u) (A P.v) * σ (R z.val)) * t +
      polar R (A P.u) (A z.val) = 0 := by
  obtain ⟨s,rfl⟩ := σ.surjective t
  have he := test P hA h (s • z)
  rw [Submodule.coe_smul_of_tower,hA,QuadraticMap.map_smul,QuadraticMap.map_smul,
    smul_eq_mul,smul_eq_mul,map_mul,map_mul,polar_smul_right,polar_smul_right,
    smul_eq_mul,smul_eq_mul] at he
  apply (mul_eq_zero.mp (show σ s * _ = 0 from ?_)).resolve_left ht
  linear_combination he

end GI.Height.OuterBudget.Quad.Cone
