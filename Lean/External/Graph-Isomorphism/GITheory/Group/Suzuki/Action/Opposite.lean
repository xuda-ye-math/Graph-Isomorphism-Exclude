module

public import GITheory.Group.Suzuki.Action.Groups
public import GITheory.Group.Suzuki.Action.BruhatMatrices

@[expose] public section

/-!
# Intersection of opposite triangular subgroups

The last column of a reversed translation records the original
parameters. Both vanish when this element is lower triangular.
-/

namespace GI.Suzuki

open Subgroup
variable {F : Type*} [Field F] {π : F ≃+* F} (hπ : ∀ x, π (π x) = x^2)

theorem reversed_shift_zero (a b : F) (h : weyl π * shift π a b * weyl π ∈ B hπ) :
    a = 0 ∧ b = 0 := by
  obtain ⟨x,y,c,he⟩ := h
  have hm := congrArg (fun g : group π => g.val.val) he
  change S π x y * D π c = T F * S π a b * T F at hm
  rw [Bruhat.reverse_both,D] at hm
  have ha := congrArg (fun m : Mat F => m 2 3) hm.symm
  have hb := congrArg (fun m : Mat F => m 1 3) hm.symm
  simp only [Matrix.mul_diagonal] at ha hb
  simpa [S] using And.intro ha hb

theorem weyl_not_normalizer : weyl π ∉ normalizer (U hπ) := by
  intro h
  have he := (mem_normalizer_iff.mp h (shift π 0 1)).mp (shift_mem_U hπ 0 1)
  rw [weyl_inv] at he
  exact one_ne_zero (reversed_shift_zero hπ 0 1 (U_le_B hπ he)).2

theorem weyl_diagonal_mem_B (c : Fˣ) : weyl π * diagonal π c * weyl π ∈ B hπ := by
  rw [weyl_diagonal,mul_assoc,weyl_mul,mul_one]
  exact diagonal_mem_B hπ _

theorem opposite_intersection {g : group π}
    (hg : g ∈ B hπ) (hw : weyl π * g * weyl π ∈ B hπ) :
    g ∈ (diagonalHom π).range := by
  obtain ⟨a,b,c,rfl⟩ := hg
  have ht : weyl π * shift π a b * weyl π ∈ B hπ := by
    have hm := mul_mem hw ((B hπ).inv_mem (weyl_diagonal_mem_B hπ c))
    rw [mul_inv_rev,mul_inv_rev,← mul_assoc,mul_inv_cancel_right,← mul_assoc,
      ← mul_assoc,mul_inv_cancel_right,weyl_inv] at hm
    exact hm
  obtain ⟨rfl,rfl⟩ := reversed_shift_zero hπ a b ht
  rw [shift_zero,one_mul]
  exact ⟨c,rfl⟩

end GI.Suzuki
