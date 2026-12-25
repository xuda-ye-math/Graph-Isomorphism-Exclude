module

public import GITheory.Group.Ree.Action.Coordinates.Multiplication

@[expose] public section

/-!
# The Ree upper unipotent subgroup

The coordinates give an equivalence with triples over the field.
The group law and inversion do not require finiteness.
-/

namespace GI.Ree

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

theorem shift_inv (hπ : Twist π) (x y z : F) :
    (shift π x y z)⁻¹ =
      shift π (-x) (-y - x * (π x)^3) (-z + x^2 * (π x)^3 - x * y) := by
  rw [inv_eq_iff_mul_eq_one,shift_mul hπ,← shift_zero π,map_neg]
  congr 1 <;> grind only

/-- The full upper unipotent subgroup. -/
def U (hπ : Twist π) : Subgroup (group π) where
  carrier := {g | ∃ x y z, shift π x y z = g}
  mul_mem' := by
    rintro _ _ ⟨x,y,z,rfl⟩ ⟨a,b,c,rfl⟩
    exact ⟨_,_,_,(shift_mul hπ x y z a b c).symm⟩
  one_mem' := ⟨0,0,0,shift_zero π⟩
  inv_mem' := by
    rintro _ ⟨x,y,z,rfl⟩
    exact ⟨_,_,_,(shift_inv hπ x y z).symm⟩

theorem mem_U (hπ : Twist π) (g : group π) :
    g ∈ U hπ ↔ ∃ x y z, shift π x y z = g := Iff.rfl

theorem shift_mem_U (hπ : Twist π) (x y z : F) : shift π x y z ∈ U hπ :=
  ⟨x,y,z,rfl⟩

/-- Reading coordinates is inverse to the product parameterization. -/
noncomputable def shiftEquiv (hπ : Twist π) : (F × F × F) ≃ U hπ :=
  Equiv.ofBijective (fun p => ⟨shift π p.1 p.2.1 p.2.2,shift_mem_U hπ _ _ _⟩) (by
    constructor
    · rintro ⟨x,y,z⟩ ⟨a,b,c⟩ he
      obtain ⟨rfl,rfl,rfl⟩ := shift_injective π (congrArg Subtype.val he)
      rfl
    · rintro ⟨_,x,y,z,rfl⟩
      exact ⟨(x,y,z),rfl⟩)

theorem U_card (hπ : Twist π) : Nat.card (U hπ) = Nat.card F ^ 3 := by
  rw [← Nat.card_congr (shiftEquiv hπ),Nat.card_prod,Nat.card_prod,← pow_two,← pow_succ']

end GI.Ree
