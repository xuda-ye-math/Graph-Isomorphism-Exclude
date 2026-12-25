module

public import GITheory.Group.Ree.Action.Coordinates.Scale
public import GITheory.Group.Ree.Action.Coordinates.Subgroup
public import GITheory.Group.Ree.Action.Weights.Torus

@[expose] public section

/-!
# The Ree split torus normalizes the upper unipotent subgroup

The triangular shape also gives the trivial intersection directly.
-/

namespace GI.Ree

variable {F : Type*} [Field F] [CharP F 3] {π : F ≃+* F}

theorem normalizes_H (hπ : Twist π) :
    H π ≤ Subgroup.normalizer (U hπ : Set (group π)) := by
  apply Subgroup.le_normalizer_iff.mpr
  intro d hd g hg
  obtain ⟨t,rfl⟩ := (mem_H π d).mp hd
  obtain ⟨x,y,z,rfl⟩ := (mem_U hπ g).mp hg
  rw [scale_shift hπ,mul_inv_cancel_right]
  exact shift_mem_U hπ _ _ _

theorem upper_U (hπ : Twist π) {g : group π} (hg : g ∈ U hπ) :
    g.val.val.IsUpperTriangular := by
  obtain ⟨x,y,z,rfl⟩ := (mem_U hπ g).mp hg
  rw [shift_matrix]
  intro i j hij
  fin_cases i <;> fin_cases j <;> first | rfl | contradiction

theorem diagonal_U (hπ : Twist π) {g : group π} (hg : g ∈ U hπ) :
    ∀ i, g.val.val i i = 1 := by
  obtain ⟨x,y,z,rfl⟩ := (mem_U hπ g).mp hg
  rw [shift_matrix]
  intro i
  fin_cases i <;> rfl

theorem disjoint_U_H (hπ : Twist π) : Disjoint (U hπ) (H π) := by
  apply Subgroup.disjoint_def.mpr
  intro g hg hd
  obtain ⟨t,rfl⟩ := (mem_H π g).mp hd
  have ht := diagonal_U hπ hg 0
  rw [diagonal_zero,← map_one π] at ht
  have ho : t = 1 := Units.ext (π.injective ht)
  rw [ho,diagonal_one]

end GI.Ree
