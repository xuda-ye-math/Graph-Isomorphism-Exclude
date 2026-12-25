module

public import GITheory.Group.Height.Outer.Suzuki.Pair

@[expose] public section

/-!
# Automorphisms centralizing the Suzuki torus

The image of a single translation determines the action on every
translation. The two diagonal weights extend the first coordinate
formula, and squares determine the entire central coordinate.
-/

namespace GI.Suzuki

open GI.Height.OuterBudget.Opposite
variable {F : Type*} [Field F] {π : F ≃+* F} (hπ : ∀ x, π (π x) = x^2)

theorem torus_parameter {x : F} (hx : x ≠ 0) : ∃ c : Fˣ, π c.val = x := by
  have hp : π.symm x ≠ 0 := (map_ne_zero_iff _ π.symm.injective).mpr hx
  exact ⟨Units.mk0 (π.symm x) hp,π.apply_symm_apply x⟩

def Weights (a : MulAut (group π)) (l d : F) : Prop :=
  ∀ x y, a (shift π x y) = shift π (x*l) ((x * π x)*d + y*(l * π l))

theorem weights (a : A hπ) (ha : ∀ c, a.val (diagonal π c) = diagonal π c) :
    ∃ l d : F, Weights a.val l d := by
  have h : a.val (shift π 1 0) ∈ (U hπ).map a.val.toMonoidHom :=
    ⟨_,shift_mem_U hπ 1 0,rfl⟩
  rw [((mem_pair _ _ _).mp a.property).1] at h
  obtain ⟨l,d,he⟩ := h
  have lift (x : F) : a.val (shift π x 0) = shift π (x*l) ((x * π x)*d) := by
    by_cases hx : x = 0
    · simp [hx,shift_zero]
    obtain ⟨c,hc⟩ := torus_parameter (π := π) hx
    have hm := congrArg (a.val) (shift_diagonal hπ c 1 0)
    rw [map_mul,map_mul,ha,← he,shift_diagonal hπ,hc,mul_one,mul_zero] at hm
    exact (mul_left_cancel hm).symm
  have center (y : F) : a.val (shift π 0 y) = shift π 0 (y * (l * π l)) := by
    obtain ⟨x,hx⟩ := weight_surjective hπ y
    change x * π x = y at hx
    rw [← hx,← shift_sq hπ x 0,map_pow,lift,shift_sq hπ,map_mul]
    ring_nf
  refine ⟨l,d,fun x y => ?_⟩
  have heq : shift π x y = shift π x 0 * shift π 0 y := by simp [shift_mul hπ]
  rw [heq,map_mul,lift,center,shift_mul hπ]
  simp

theorem weights_commute [IsSimpleGroup (group π)] {a b : A hπ} {l d k e : F}
    (ha : Weights a.val l d) (hb : Weights b.val k e) : a * b = b * a := by
  have he : (b*a)⁻¹ * (a*b) = 1 := by
    apply pair_ext hπ
    rintro _ ⟨x,y,rfl⟩
    change (b*a).val.symm (a.val (b.val (shift π x y))) = shift π x y
    apply (b*a).val.symm_apply_eq.mpr
    change a.val (b.val (shift π x y)) = b.val (a.val (shift π x y))
    rw [hb,ha,ha,hb,map_mul,map_mul]
    congr 1 <;> ring
  exact (inv_mul_eq_one.mp he).symm

end GI.Suzuki
