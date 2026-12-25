module

public import GITheory.LogSquared.Positions.MoveMass

@[expose] public section

/-!
# A low-mass flag for any prescribed lift among conjugate blocks
-/

noncomputable section
namespace GI.LogSquared.Positions
open GI.Vector.Source Function Subgroup

namespace Movement
open GI.FiniteAlgebra Module
variable {G E V : Type} [Group G] [Field E] [AddCommGroup V] [Module E V]
    (ρ : LinearRight E G V) (Y : Subgroup G) {n : ℕ} (A : Flag ρ Y n)

variable {I : Type} [Fintype I] (B : I → Subgroup G) (hb : ∀ i, B i ≤ Y)
    [FiniteDimensional E V]
include hb

omit [FiniteDimensional E V] in
theorem Flag.sum_mass :
    ∑ i, (A.restrict ρ Y (hb i)).mass ρ (B i) =
      ∑ j, (A.active ρ Y B j).card * A.size ρ Y j := by
  classical
  unfold mass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← smul_eq_mul,← Finset.sum_const]
  unfold active
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : Silent ρ (B i) (A.term j.castSucc) (A.term j.succ) <;>
    simp [restrict,changeAt,h,size]
  rfl

open RankLayer
theorem Flag.select [Nonempty I] (H : Subgroup G)
    (he : ∀ i, ∃ g : G, H.map (MulAut.conj g).toMonoidHom = B i)
    (ha : ∀ j, (A.active ρ Y B j).card ≤ Nat.clog 2 (A.size ρ Y j)*exponent) :
    ∃ D : Flag ρ H n, Fintype.card I * D.mass ρ H ≤
      (Nat.clog 2 (finrank E V)*exponent) * finrank E V := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ
    (fun l => (A.restrict ρ Y (hb l)).mass ρ (B l)) Finset.univ_nonempty
  obtain ⟨g,hg⟩ := he i
  obtain ⟨D,hD⟩ := Flag.backwards ρ _ (A.restrict ρ Y (hb i)) g hg
  refine ⟨D,?_⟩
  have hsum := Finset.sum_le_sum fun k hk => hD.trans (hi k hk)
  rw [Finset.sum_const,smul_eq_mul,Finset.card_univ,A.sum_mass ρ Y B hb] at hsum
  refine hsum.trans ?_
  conv_rhs => rhs; rw [← A.total ρ Y]
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have hu : A.size ρ Y j ≤ finrank E V := by
    rw [← A.total ρ Y]
    exact Finset.single_le_sum (f := A.size ρ Y) (fun _ _ => Nat.zero_le _) hj
  exact Nat.mul_le_mul_right _ ((ha j).trans (Nat.mul_le_mul_right _ (Nat.clog_mono_right _ hu)))

end Movement

end GI.LogSquared.Positions
end

