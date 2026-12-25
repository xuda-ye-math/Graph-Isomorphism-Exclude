module

public import GITheory.Group.Ree.Action.Coordinates.Series
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Orders in the small Ree unipotent group

The first coordinate distinguishes elements of order nine from those
of order dividing three. The argument applies without counting points.
-/

namespace GI.Ree

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

theorem shift_nine (hπ : Twist π) (x y z : F) :
    shift π x y z ^ 9 = 1 := by
  rw [show 9 = 3 * 3 by decide,pow_mul,shift_cube hπ,shift_cube hπ]
  simp [shift_zero]

theorem U_isPGroup (hπ : Twist π) : IsPGroup 3 (U hπ) := by
  rintro ⟨_,x,y,z,rfl⟩
  exact ⟨2,Subtype.ext (shift_nine hπ x y z)⟩

theorem orderOf_shift (hπ : Twist π) {x : F} (hx : x ≠ 0) (y z : F) :
    orderOf (shift π x y z) = 9 := by
  apply orderOf_eq_prime_pow (p := 3) (n := 1) _ (shift_nine hπ x y z)
  rw [pow_one,shift_cube hπ,← shift_zero π]
  intro he
  exact hx (by simpa using (shift_injective π he).2.2)

theorem V_card (hπ : Twist π) : Nat.card (V hπ) = Nat.card F ^ 2 := by
  let f : F × F → V hπ := fun p => ⟨shift π 0 p.1 p.2,shift_mem_V hπ _ _⟩
  have hf : Function.Bijective f := by
    constructor
    · rintro ⟨y,z⟩ ⟨t,b⟩ he
      obtain ⟨rfl,rfl⟩ := (shift_injective π (congrArg Subtype.val he)).2
      rfl
    · rintro ⟨_,y,z,rfl⟩
      exact ⟨(y,z),rfl⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf),Nat.card_prod,pow_two]

theorem Z_card (π : F ≃+* F) : Nat.card (Z π) = Nat.card F := by
  let f : F → Z π := fun z => ⟨shift π 0 0 z,shift_mem_Z π z⟩
  have hf : Function.Bijective f := by
    constructor
    · exact fun _ _ he => (shift_injective π (congrArg Subtype.val he)).2.2
    · rintro ⟨_,z,rfl⟩
      exact ⟨z,rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective f hf)).symm

end GI.Ree
