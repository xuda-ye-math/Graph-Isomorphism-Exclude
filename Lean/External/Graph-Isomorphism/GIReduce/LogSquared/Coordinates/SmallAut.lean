module

public import GIReduce.LogSquared.Coordinates.Pivots
public import GITheory.FPT.Estimates

@[expose] public section

/-! # A polynomial search bound in the size of a listed simple factor -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Coordinates.Native

open GI.LogSquared.Models GI.Vector.Coordinates GI.FiniteAlgebra
open GI.Vector.Affine
variable {p d : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {N : Frame.{0,0} p P d} (C : N.Chief) (i : C.activeSlots)
    [Nontrivial N.V] [DecidableEq P]

open GI.Simple

private theorem aut_order (main : GI.CFSG) (T : Type) [Group T] [Finite T]
    [IsSimpleGroup T] [Group.IsPerfect T] {k : ℕ} (hk : 20282 ≤ k) : Nat.card (MulAut T) ≤ Nat.card T ^ k := by
  by_cases ha : NaturalAlternating T
  · have ht : 2 ≤ Nat.card T := Finite.one_lt_card
    have he := Subgroup.card_eq_card_quotient_mul_card_subgroup (Simple.inner T)
    rw [← Nat.card_congr
      (show T ≃* Simple.inner T from MonoidHom.ofInjective conj_injective).toEquiv] at he
    change Nat.card (MulAut T) = Nat.card (Outer T) * Nat.card T at he
    rw [he,ha.outer_card]
    apply (Nat.mul_le_mul_right _ ht).trans
    rw [← pow_two (Nat.card T)]
    exact Nat.pow_le_pow_right (Nat.card_pos (α := T)) ((by decide : 2 ≤ 20282).trans hk)
  have extend {a b : ℕ} (h : Nat.card (MulAut T) ≤ Nat.card T ^ a) (hle : a ≤ b) :
      Nat.card (MulAut T) ≤ Nat.card T ^ b := h.trans (Nat.pow_le_pow_right Nat.card_pos hle)
  exact extend (main.aut_power ha) hk

def imageCap := (table C i).rows.length ^ 20282

omit [DecidableEq P] [Nontrivial N.V] in
theorem image_bound (main : GI.CFSG) : Nat.card (C.movingAut i).range ≤ imageCap C i := by
  rw [imageCap,CoverTable.length]
  exact (Subgroup.card_le_card_group _).trans (aut_order main (C.movingType i) le_rfl)

theorem image_test (g : C.slotFix i) :
    C.activeTest i g = true ↔ g ∈ (C.movingAut i).ker :=
  (C.activeTest_spec i g).trans (C.fixed_iff i g)

end GI.LogSquared.Coordinates.Native
end
