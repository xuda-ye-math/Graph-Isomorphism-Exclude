module

public import GITheory.Group.Ree.Action.Coordinates.Factors
public import GITheory.Group.Ree.Action.Coordinates.Subgroup

@[expose] public section

/-!
# The two smaller coordinate subgroups of the Ree unipotent group

The last two coordinates form an abelian subgroup, while elements in
the last coordinate commute with every unipotent element. The cube
detects the vanishing of the first coordinate.
-/

namespace GI.Ree

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

theorem shift_cube (hπ : Twist π) (x y z : F) :
    shift π x y z ^ 3 = shift π 0 0 (-(x ^ 2 * (π x)^3)) := by
  rw [pow_succ,pow_two,shift_mul hπ,shift_mul hπ]
  congr 1 <;> grind only

theorem shift_commute_V (hπ : Twist π) (x y z t b : F) :
    shift π x y z * shift π 0 t b =
      shift π 0 0 (x*t) * (shift π 0 t b * shift π x y z) := by
  rw [shift_mul hπ,shift_mul hπ 0 t,shift_mul hπ,map_zero]
  congr 1 <;> ring

theorem shift_commute_Z (hπ : Twist π) (x y z b : F) :
    Commute (shift π x y z) (shift π 0 0 b) := by
  simpa only [Commute,SemiconjBy,mul_zero,shift_zero,one_mul] using shift_commute_V hπ x y z 0 b

theorem shift_mul_V (hπ : Twist π) (y z t b : F) :
    shift π 0 y z * shift π 0 t b = shift π 0 (y+t) (z+b) := by
  simp [shift_mul hπ]

def V (hπ : Twist π) : Subgroup (group π) where
  carrier := {g | ∃ y z, shift π 0 y z = g}
  mul_mem' := by
    rintro _ _ ⟨y,z,rfl⟩ ⟨t,b,rfl⟩
    exact ⟨_,_,(shift_mul_V hπ y z t b).symm⟩
  one_mem' := ⟨0,0,shift_zero π⟩
  inv_mem' := by
    rintro _ ⟨y,z,rfl⟩
    exact ⟨-y,-z,by simp [shift_inv hπ]⟩

theorem mem_V (hπ : Twist π) (g : group π) :
    g ∈ V hπ ↔ ∃ y z, shift π 0 y z = g := Iff.rfl

theorem shift_mem_V (hπ : Twist π) (y z : F) : shift π 0 y z ∈ V hπ :=
  ⟨y,z,rfl⟩

theorem V_le_U (hπ : Twist π) : V hπ ≤ U hπ := by
  rintro _ ⟨y,z,rfl⟩
  exact shift_mem_U hπ _ _ _

def Z (π : F ≃+* F) : Subgroup (group π) where
  carrier := {g | ∃ z, shift π 0 0 z = g}
  mul_mem' := by
    rintro _ _ ⟨z,rfl⟩ ⟨c,rfl⟩
    exact ⟨_,(shift_root_add π z c).symm⟩
  one_mem' := ⟨0,shift_zero π⟩
  inv_mem' := by
    rintro _ ⟨z,rfl⟩
    exact ⟨-z,by rw [eq_inv_iff_mul_eq_one,shift_root_add,neg_add_cancel,shift_zero]⟩

theorem mem_Z (π : F ≃+* F) (g : group π) :
    g ∈ Z π ↔ ∃ z, shift π 0 0 z = g := Iff.rfl

theorem shift_mem_Z (π : F ≃+* F) (z : F) : shift π 0 0 z ∈ Z π :=
  ⟨z,rfl⟩

theorem Z_le_V (hπ : Twist π) : Z π ≤ V hπ := by
  rintro _ ⟨z,rfl⟩
  exact shift_mem_V hπ _ _

theorem cube_mem_Z (hπ : Twist π) {g : group π} (hg : g ∈ U hπ) : g ^ 3 ∈ Z π := by
  obtain ⟨x,y,z,rfl⟩ := (mem_U hπ g).mp hg
  rw [shift_cube hπ]
  exact shift_mem_Z π _

theorem mem_V_iff_cube (hπ : Twist π) {g : group π} (hg : g ∈ U hπ) :
    g ∈ V hπ ↔ g ^ 3 = 1 := by
  constructor
  · rintro ⟨y,z,rfl⟩
    simp [shift_cube hπ,shift_zero]
  · obtain ⟨x,y,z,rfl⟩ := (mem_U hπ g).mp hg
    rw [shift_cube hπ,← shift_zero π]
    intro he
    have hx : x = 0 := by simpa using (shift_injective π he).2.2
    rw [hx]
    exact shift_mem_V hπ _ _

end GI.Ree
