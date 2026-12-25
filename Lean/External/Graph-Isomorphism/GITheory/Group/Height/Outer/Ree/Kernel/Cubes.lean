module

public import GITheory.Group.Ree.Action.Coordinates.Central
public import GITheory.Group.Ree.Action.Coordinates.Scale
public import GITheory.Group.Ree.Action.Weights.Torus

@[expose] public section

/-!
# Cubes in the small Ree unipotent subgroup

The coefficient of a cube is the negative of the inverse of the
first torus character, evaluated at the first coordinate. Hence the
cubes fill Z and their fibers are precisely the cosets of V.
-/

namespace GI.Height.OuterBudget.SmallRee

open GI.Ree

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

omit [CharP F 3] in
theorem first_injective (hπ : Twist π) {x a : F}
    (he : x ^ 2 * (π x) ^ 3 = a ^ 2 * (π a) ^ 3) : x = a := by
  by_cases hx : x = 0
  · subst x
    symm
    simpa using he
  by_cases ha : a = 0
  · subst a
    simpa using he
  obtain ⟨t,ht⟩ := scalar_surjective hπ x hx
  obtain ⟨u,hu⟩ := scalar_surjective hπ a ha
  have htu : t = u := by
    apply Units.ext
    rw [← scalar_inverse hπ t,← scalar_inverse hπ u,ht,hu,he]
  rw [← ht,← hu,htu]

theorem cubes (hπ : Twist π) (g : group π) :
    g ∈ Z π ↔ ∃ x ∈ U hπ, x ^ 3 = g := by
  constructor
  · rintro ⟨z,rfl⟩
    by_cases hz : z = 0
    · exact ⟨1,(U hπ).one_mem,by rw [hz,shift_zero,one_pow]⟩
    let t := Units.mk0 (-z) (neg_ne_zero.mpr hz)
    refine ⟨_,shift_mem_U hπ (scalar π t) 0 0,?_⟩
    rw [shift_cube hπ,scalar_inverse hπ t]
    change shift π 0 0 (- -z) = _
    rw [neg_neg]
  rintro ⟨x,hx,rfl⟩
  exact cube_mem_Z hπ hx

theorem cube_cosets (hπ : Twist π) :
    ∀ g ∈ U hπ, ∀ k ∈ U hπ, g ^ 3 = k ^ 3 → ∃ v ∈ V hπ, k = g * v := by
  rintro _ ⟨x,y,z,rfl⟩ _ ⟨a,b,c,rfl⟩ he
  rw [shift_cube hπ,shift_cube hπ] at he
  obtain rfl := first_injective hπ (neg_injective (shift_injective π he).2.2)
  refine ⟨_,shift_mem_V hπ (b-y) (c-z),?_⟩
  simp [shift_mul hπ]

theorem center_orbit (hπ : Twist π) :
    ∀ g ∈ Z π, ∀ k ∈ Z π, g ≠ 1 → k ≠ 1 → ∃ t ∈ H π, t * g = k * t := by
  rintro _ ⟨x,rfl⟩ _ ⟨y,rfl⟩ hx hy
  have hx' : x ≠ 0 := fun h => hx (by rw [h,shift_zero])
  have hy' : y ≠ 0 := fun h => hy (by rw [h,shift_zero])
  let t := Units.mk0 (y/x) (div_ne_zero hy' hx')
  refine ⟨_,diagonal_mem_H π t,?_⟩
  rw [scale_shift hπ,mul_zero,mul_zero,show t.val * x = y from div_mul_cancel₀ y hx']

end GI.Height.OuterBudget.SmallRee
