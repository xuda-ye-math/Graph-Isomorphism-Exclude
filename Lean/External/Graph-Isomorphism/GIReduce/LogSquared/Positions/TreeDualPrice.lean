module

public import GIReduce.LogSquared.Positions.TreeDualCost

@[expose] public section

/-!
# Local budgets for a dual representation at the section cutoff
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
namespace DualAxis
open GI.Vector.Source GI.Linear GI.RadicalFree Subgroup
open GI.Abelian.Heavy.Normalizer
open scoped GI.Linear

open Module GI.LogSquared.Models Discrepancy
variable {T : Type} [Group T] {p n w r : ℕ}

structure Price (D : Paired T p n) (w r : ℕ) : Prop where
  fits : w ≤ r
  natural : n ≤ 32*w
  dimension : r^3 ≤ (32*D.model.dimension)^4
  matrix : D.model.dimension*n ≤ 128 * Nat.clog 2 (Nat.card T)
  order : Nat.clog 2 (Nat.card D.position) ≤ 65 * (D.model.dimension*n)
  period : Periods D.position (2^(33*w))
  kernel : r.sqrt * Nat.clog 2 (Nat.card D.first.ker) ≤ 1024*w

theorem sqrt_dimension {m : ℕ} (h : r^3 ≤ m^4) : r.sqrt ≤ m := by
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  have hs : r.sqrt^2 ≤ r := by rw [sq]; exact Nat.sqrt_le _
  rw [show 4 = 2*2 by decide,pow_mul]
  apply (Nat.pow_le_pow_left hs 2).trans
  by_cases hr : r = 0
  · simp [hr]
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hr) (by decide : 2 ≤ 3)).trans h

theorem price (D : Paired T p n) (hl : 2^(sectionBits r) < Nat.card T)
    (hw : w ≤ r) (hn : n ≤ 32*w) (hk : Nat.card D.q.ker ≤ 2^w)
    (hs : Nat.card D.first.ker ≤ Nat.card D.model.field) :
    Price D w r := by
  have hd := lower_dimension D hl (hn.trans (Nat.mul_le_mul_left 32 hw))
  refine ⟨hw,hn,hd,?_,?_,?_,?_⟩
  · have ht := D.matrixBits 0
    rwa [D.dim] at ht
  · have hr : r ≤ sectionBits r := by
      by_cases he : r = 0
      · simp [he]
      exact (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
        ((Nat.pow_le_pow_right (Nat.pos_of_ne_zero he) (by decide : 4 ≤ 7)).trans
          (Nat.find_spec (seventh_exists r)))
    have ht := hk.trans ((Nat.pow_le_pow_right (by decide) (hw.trans hr)).trans hl.le)
    apply Nat.clog_le_of_le_pow
    rw [mul_comm,pow_mul]
    exact (pair_order D ht).trans (Nat.pow_le_pow_left
      ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) D.lower)) _)
  · intro x
    obtain ⟨a,ha,hb,he⟩ := pair_period D hk x
    exact ⟨a,ha,hb.trans (Nat.pow_le_pow_right (by decide) (by omega)),he⟩
  refine (Nat.mul_le_mul (sqrt_dimension hd) (Nat.clog_mono_right 2 hs)).trans ?_
  rw [Nat.mul_assoc,D.model.cost]
  omega

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

