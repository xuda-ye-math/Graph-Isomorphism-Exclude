module

public import GITheory.Auxiliary.SingleExponential.Central.Family

@[expose] public section

/-!
# Dimension accounting for the whole prescription

A change to the common field preserves the original block dimensions
over the base field. The index of the derived stabilizer is paid only
in the enlarged summand. Summing over the orbits retains the same factor.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Operators Module Matrix
open scoped Kronecker

variable {F G I : Type} [Field F] [Group G]

namespace Prescription

variable {Q : Type} {P : Prescription F G I}
variable {X : Type} [Fintype X] [DecidableEq X] {π : G →* Equiv.Perm X}

open Encoding

open Module

private theorem axes (F J L : Type) [Field F] [Fintype J] [Field L] [Algebra F L] [Finite L] :
    finrank F (J → L) = Nat.card J * finrank F L := by
  rw [finrank_pi_fintype,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

namespace Chart

variable (C : P.Chart π)

variable [Fintype I]

theorem original_rank :
    finrank F P.W = Nat.card I * (Nat.card (P.Axes C.E.B.i) * finrank F C.E.B.L) := by
  have h (i : I) : finrank F (P.Block i) = Nat.card (P.Axes C.E.B.i) * finrank F C.E.B.L := by
    obtain ⟨z,rfl⟩ := C.E.onto i
    exact (C.E.change z).symm.finrank_eq.trans (axes F _ _)
  unfold W
  rw [finrank_pi_fintype]
  simp only [h,Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card]

theorem auxiliary_rank :
    finrank F (C.E.SpaceOver C.T) ≤ finrank F P.W * 2 ^ (1483 * Fintype.card X + 1) := by
  let A := P.Axes C.E.B.i
  let d := finrank F C.E.B.L
  have ht : Nat.card (Coupling.Total C.E.R C.E.D C.E.B.D C.T) ≤
      (2 ^ (2 * Fintype.card X) * Nat.card I * Nat.card A) * 2 ^ (1481 * Fintype.card X + 1) := by
    refine (Coupling.width C.E.R C.size).trans (Nat.mul_le_mul_right _ ?_)
    unfold Coupling.Main
    rw [Nat.card_prod]
    exact Nat.mul_le_mul_right _ C.copies
  refine ((axes F _ _).le.trans (Nat.mul_le_mul_right d ht)).trans ?_
  rw [C.original_rank,show 1483 * Fintype.card X + 1 =
    2 * Fintype.card X + (1481 * Fintype.card X + 1) by omega,pow_add _ (2 * Fintype.card X)]
  exact le_of_eq (by dsimp [A,d]; ac_rfl)

theorem width : finrank F C.U ≤ finrank F P.W * 2 ^ (1483 * Fintype.card X + 2) := by
  unfold U Expansion.enlarged
  rw [finrank_prod]
  refine (Nat.add_le_add_left C.auxiliary_rank _).trans ?_
  rw [pow_succ _ (1483 * Fintype.card X + 1),← mul_assoc]
  have := Nat.le_mul_of_pos_right (finrank F P.W) (Nat.two_pow_pos (1483 * Fintype.card X + 1))
  omega

end Chart

namespace Partition

variable [Fintype Q] [DecidableEq Q] [Fintype I] (R : P.Partition Q)
    (C : ∀ q, (R.sub q).Chart π)

theorem dimension :
    finrank F (R.U C) ≤ finrank F P.W * 2 ^ (1483 * Fintype.card X + 2) := by
  unfold U
  rw [finrank_pi_fintype,R.group.finrank_eq,finrank_pi_fintype,Finset.sum_mul]
  exact Finset.sum_le_sum fun q _ => (C q).width

end Partition

end Prescription
end GI.Auxiliary.SingleExponential.Central
