module

public import GITheory.Group.Height.Outer.PSL2.Weyl

@[expose] public section

/-!
# Coordinates of the pair stabilizer

An automorphism preserving both opposite root groups acts additively
on each coefficient field. The Weyl identity relates the two additive
bijections before any normalization by a scalar.
-/

noncomputable section

namespace GI.Height.OuterBudget.RankTwo

open scoped MatrixGroups

variable {F : Type*} [Field F] [Finite F]

def coordinate (r : F → PSL(2,F)) (hi : Function.Injective r)
    (ha : ∀ x y : F, r (x+y) = r x * r y)
    (e : MulAut PSL(2,F)) (h : ∀ x, ∃ y, e (r x) = r y) : F ≃+ F :=
  let f := fun x => Classical.choose (h x)
  have hf (x) : e (r x) = r (f x) := Classical.choose_spec (h x)
  have hinj : Function.Injective f := fun x y hxy =>
    hi (e.injective ((hf x).trans ((congrArg r hxy).trans (hf y).symm)))
  { toEquiv := Equiv.ofBijective f ⟨hinj,Finite.surjective_of_injective hinj⟩
    map_add' := by
      intro x y
      apply hi
      change r (f (x+y)) = r (f x + f y)
      rw [← hf,ha,map_mul,hf,hf,ha] }

theorem inverse_mem (r : F → PSL(2,F)) (hi : Function.Injective r)
    (ha : ∀ x y : F, r (x+y) = r x * r y)
    (e : MulAut PSL(2,F)) (h : ∀ x, ∃ y, e (r x) = r y) :
    ∀ x, ∃ y, e⁻¹ (r x) = r y := by
  intro x
  obtain ⟨y,rfl⟩ := (coordinate r hi ha e h).surjective x
  refine ⟨y,?_⟩
  have he : e (r y) = r (coordinate r hi ha e h y) := Classical.choose_spec (h y)
  rw [← he,MulAut.inv_apply,e.symm_apply_apply]

def pair (F : Type*) [Field F] [Finite F] : Subgroup (MulAut PSL(2,F)) where
  carrier := {e | Preserves e}
  one_mem' := ⟨fun x => ⟨x,rfl⟩,fun x => ⟨x,rfl⟩⟩
  mul_mem' := by
    intro e f he hf
    have comp (r : F → PSL(2,F)) (ha : ∀ x, ∃ y, e (r x) = r y)
        (hb : ∀ x, ∃ y, f (r x) = r y) : ∀ x, ∃ y, (e*f) (r x) = r y := by
      intro x
      obtain ⟨y,hy⟩ := hb x
      obtain ⟨z,hz⟩ := ha y
      exact ⟨z,(congrArg e hy).trans hz⟩
    exact ⟨comp upper he.1 hf.1,comp lower he.2 hf.2⟩
  inv_mem' := fun {e} he =>
    ⟨inverse_mem upper upper_injective upper_add e he.1,
      inverse_mem lower lower_injective lower_add e he.2⟩

def first (e : pair F) : F ≃+ F :=
  coordinate upper upper_injective upper_add e.val e.property.1

def second (e : pair F) : F ≃+ F :=
  coordinate lower lower_injective lower_add e.val e.property.2

theorem on_upper (e : pair F) (x : F) : e.val (upper x) = upper (first e x) :=
  Classical.choose_spec (e.property.1 x)

theorem on_lower (e : pair F) (x : F) : e.val (lower x) = lower (second e x) :=
  Classical.choose_spec (e.property.2 x)

theorem first_mul (e f : pair F) (x : F) : first (e*f) x = first e (first f x) := by
  apply upper_injective
  rw [← on_upper,← on_upper,← on_upper]
  rfl

theorem first_square (e : pair F) (x y : F) :
    first e (x^2 * y) = (first e x)^2 * second e y := by
  by_cases hx : x = 0
  · simp [hx]
  have h := congrArg e.val (weyl hx y)
  simp only [map_mul,on_upper,on_lower,map_neg] at h
  exact neg_injective (read_shift _ _ _ _ h)

theorem first_second (e : pair F) (y : F) :
    first e y = (first e 1)^2 * second e y := by
  simpa using first_square e 1 y

theorem first_one_ne (e : pair F) : first e 1 ≠ 0 :=
  fun h => one_ne_zero (first e |>.injective (h.trans (map_zero (first e)).symm))

end GI.Height.OuterBudget.RankTwo
