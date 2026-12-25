module

public import GITheory.LogSquared.Positions.MoveActivity

@[expose] public section

/-!
# Summing movement with arbitrary block weights
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {U W : Submodule E V}
open GI.Vector.Affine GI.Abelian.Types

variable {n : ℕ} (A : Flag ρ Y n) {I : Type} [Fintype I] (B : I → Subgroup G)

variable [FiniteDimensional E V] [∀ i, Group.IsPerfect (B i)]
    (hb : ∀ i, B i ≤ Y) {b : ℕ} (hs : ∀ i, ∃ s : List G, listGroup s = B i ∧ s.length ≤ b)
include hb hs

theorem Flag.charge [DecidableEq I] (i : I) :
    amount ρ (B i) ≤ 2*b*∑ j, if i ∈ A.active ρ Y B j then A.size ρ Y j else 0 := by
  classical
  obtain ⟨s,h₁,h₂⟩ := hs i
  refine (flag_bound ρ (B i) h₁ (A.restrict ρ Y (hb i))).trans
    (Nat.mul_le_mul (Nat.mul_le_mul_left 2 h₂) ?_)
  unfold mass
  apply Finset.sum_le_sum
  intro j _
  by_cases h : Silent ρ (B i) (A.term j.castSucc) (A.term j.succ)
  · simp [changeAt,restrict,h]
  · rw [ite_eq_left ((A.mem_active ρ Y B j i).mpr h)]
    unfold changeAt
    split
    · exact Nat.zero_le _
    · exact le_rfl

theorem Flag.weighted (w : I → ℕ) :
    ∑ i, w i * amount ρ (B i) ≤
      2*b*∑ j, (∑ i ∈ A.active ρ Y B j, w i) * A.size ρ Y j := by
  classical
  refine (Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (w i)
    (A.charge ρ Y B hb hs i)).trans ?_
  simp_rw [mul_left_comm (w _) (2*b),← Finset.mul_sum]
  apply Nat.mul_le_mul_left
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro j _
  rw [Finset.sum_mul]
  simp only [mul_ite,mul_zero,← Finset.sum_filter,Finset.filter_mem_eq_inter,
    Finset.univ_inter,le_refl]

theorem Flag.families (F : I → Finset I) (L : I → ℕ)
    (ha : SimpleFlag ρ Y A) (ht : Symmetric ρ Y A B F)
    (he : ∀ i, ∀ x ∈ F i, L x = L i) {c : ℕ}
    (hr : ∀ j, ∀ i ∈ A.active ρ Y B j, (A.active ρ Y B j).card^2 * L i ≤ c * A.size ρ Y j) :
    ∑ i, (F i).card * L i * amount ρ (B i) ≤ 2*b*(c * (finrank E V)^2) := by
  refine (A.weighted ρ Y B hb hs (fun i => (F i).card * L i)).trans
    (Nat.mul_le_mul_left _ ?_)
  rw [← A.total ρ Y]
  exact Incidence.total _ F L (A.coverage ρ Y B ha hb F ht) he hr

end Movement

end GI.LogSquared.Positions
end

