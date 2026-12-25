module

public import GITheory.LogSquared.Positions.MoveSums

@[expose] public section

/-!
# Two simultaneous movement estimates from profiles on the active sets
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

open RankLayer

def axisBits (T : I → Type) [∀ i, Group (T i)] (i : I) : ℕ := Nat.clog 2 (Simple.minIndex (T i))

variable [FiniteDimensional E V] [∀ i, Group.IsPerfect (B i)]
    (hb : ∀ i, B i ≤ Y) {b : ℕ} (hs : ∀ i, ∃ s : List G, listGroup s = B i ∧ s.length ≤ b)
    (T : I → Type) [∀ i, Group (T i)] {w : ℕ}
    (hp : ∀ j, Profile (fun i : ↥(A.active ρ Y B j) => T i) (A.size ρ Y j) exponent w)
include hb hs hp

theorem Flag.unweighted :
    ∑ i, amount ρ (B i) ≤ 2*b*((Nat.clog 2 (finrank E V)*exponent) * finrank E V) := by
  classical
  have h := A.weighted ρ Y B hb hs (fun _ => 1)
  simp only [one_mul,Finset.sum_const,smul_eq_mul,mul_one] at h
  refine h.trans (Nat.mul_le_mul_left _ ?_)
  conv_rhs => rhs; rw [← A.total ρ Y]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j _
  have he : A.size ρ Y j ≤ finrank E V := by
    rw [← A.total ρ Y]
    exact Finset.single_le_sum (f := A.size ρ Y) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  have hj := RankLayer.count (hp j)
  rw [Fintype.card_coe] at hj
  exact Nat.mul_le_mul_right _ (hj.trans (Nat.mul_le_mul_right _ (Nat.clog_mono_right 2 he)))

theorem Flag.block_weight (F : I → Finset I)
    (ha : SimpleFlag ρ Y A) (ht : Symmetric ρ Y A B F)
    (he : ∀ i, ∀ x ∈ F i, axisBits T x = axisBits T i) :
    ∑ i, (F i).card * axisBits T i * amount ρ (B i) ≤
      2*b*((2*exponent)^2*4*w * (finrank E V)^2) := by
  apply A.families ρ Y B hb hs F _ ha ht he
  intro j i hi
  have h := quadratic (hp j) ⟨i,hi⟩
  rw [Fintype.card_coe,mul_comm (A.size ρ Y j) w,← mul_assoc] at h
  exact h

end Movement

end GI.LogSquared.Positions
end

