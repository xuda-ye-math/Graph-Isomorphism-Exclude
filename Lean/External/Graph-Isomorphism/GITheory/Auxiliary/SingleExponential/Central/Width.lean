module

public import GITheory.Auxiliary.SingleExponential.Central.Coupling

@[expose] public section

/-!
# Width of the linear encoding

Only reachable cuts are retained. Their number is at most the size of
the power set, and the width of each coset orbit is paid once. The
reciprocal action occurs twice, on the space and on its dual.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Central

open Equiv Slices
open scoped Kronecker

variable {G X I : Type} [Group G] [Fintype X] [DecidableEq X] {π : G →* Perm X}
    {F P D T : Type} [Field F] [Fintype D] [DecidableEq D] [Fintype T] [DecidableEq T]

theorem Cut.Atlas.width {K : Subgroup (Perm X)} (A : Cut.Atlas K) :
    Nat.card A.J ≤ 2 ^ (485 * Fintype.card X) := by
  classical
  let S := {s : Finset X // Cut.Reach K s}
  let B := fun s : S => (Cut.group K s.val).subgroupOf K
  let code := fun u : Σ s : S, K ⧸ B s => A.point u.1.val u.1.property u.2.out⁻¹
  have onto : Function.Surjective code := by
    intro i
    let s : S := ⟨A.part i,A.reachable i⟩
    let b : K ⧸ B s := QuotientGroup.mk (A.r i)⁻¹
    refine ⟨⟨s,b⟩,A.point_iff.mpr ⟨rfl,?_⟩⟩
    change b.out⁻¹ * (A.r i)⁻¹ ∈ B s
    exact QuotientGroup.eq.mp (show (b.out : K ⧸ B s) = QuotientGroup.mk (A.r i)⁻¹ from
      Quotient.out_eq b)
  refine (Nat.card_le_card_of_surjective _ onto).trans ?_
  rw [Nat.card_sigma]
  have hb (s : S) : Nat.card (K ⧸ B s) ≤ 2 ^ (484 * Fintype.card X) := by
    rw [← Subgroup.index_eq_card]
    exact s.property.good
  refine (Finset.sum_le_sum (fun s _ => hb s)).trans ?_
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul]
  have hc : Fintype.card S ≤ Fintype.card (Finset X) := Fintype.card_subtype_le _
  refine (Nat.mul_le_mul_right _ hc).trans ?_
  rw [Fintype.card_finset,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem tests_width (X : Type) [Fintype X] [DecidableEq X] :
    Nat.card (Tests X) ≤ 2 ^ (16006 * Fintype.card X) + Fintype.card X + 6 := by
  rw [Nat.card_sum,Nat.card_sum,Nat.card_fin,Nat.card_prod,Nat.card_eq_fintype_card (α := X)]
  have hd := Nat.mul_le_mul (Coloring.domain_card X) (Coloring.domain_card X)
  rw [← pow_add,show 8003 * Fintype.card X + 8003 * Fintype.card X =
    16006 * Fintype.card X by omega] at hd
  omega

namespace Coupling

variable (R : Marking π I) [Finite I] [Finite P]

omit [DecidableEq D] [DecidableEq T] in
theorem total_size :
    Nat.card (Total R P D T) =
      Nat.card (Main I P D) * (1 + Nat.card R.T.J * Nat.card T ^ 2) := by
  simp only [Total,Main,Extra,Fiber,Marking.Z,Nat.card_sum,Nat.card_prod]
  ring

omit [DecidableEq D] [DecidableEq T] in
theorem width (ht : Nat.card T ≤ 2 ^ (498 * Fintype.card X)) :
    Nat.card (Total R P D T) ≤ Nat.card (Main I P D) * 2 ^ (1481 * Fintype.card X + 1) := by
  rw [total_size]
  apply Nat.mul_le_mul_left
  have h := Nat.mul_le_mul R.T.width (Nat.pow_le_pow_left ht 2)
  rw [← pow_mul,← pow_add,show 485 * Fintype.card X + 498 * Fintype.card X * 2 =
    1481 * Fintype.card X by omega] at h
  have hp := Nat.two_pow_pos (1481 * Fintype.card X)
  rw [pow_succ _ (1481 * Fintype.card X)]
  omega

end Coupling
end GI.Auxiliary.SingleExponential.Central
