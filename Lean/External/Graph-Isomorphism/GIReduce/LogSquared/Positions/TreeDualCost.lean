module

public import GIReduce.LogSquared.Positions.TreeDualCouple

@[expose] public section

/-!
# Count a paired position using its inherited kernel and its natural model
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
variable {T : Type} [Group T] {p n w : ℕ} (D : Paired T p n)

theorem pair_period (hk : Nat.card D.q.ker ≤ 2^w) : Periods D.position (2^(n+w)) := by
  let _ := D.firstTable
  let _ := D.secondTable
  have he := faithful_periods D.model.cover.matrix D.model.cover.faithful
  rw [D.model.cover.dimension,D.model.cost] at he
  intro x
  obtain ⟨a,ha,hb,hm⟩ := he (D.second x)
  let y : D.second.ker := ⟨x^a,MonoidHom.mem_ker.mpr ((map_pow D.second x a).trans hm)⟩
  refine ⟨a * orderOf y,Nat.mul_pos ha (orderOf_pos y),?_,?_⟩
  · rw [pow_add]
    have hl : orderOf y ≤ Nat.card D.q.ker :=
      (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard y)).trans_eq
        (Nat.card_congr D.kernelEquiv)
    exact Nat.mul_le_mul hb (hl.trans hk)
  · rw [pow_mul]
    exact congrArg Subtype.val (pow_orderOf_eq_one y)

theorem pair_order (hk : Nat.card D.q.ker ≤ Nat.card T) :
    Nat.card D.position ≤ Nat.card T ^ 65 := by
  let _ := D.secondTable
  have ht := D.model.length
  rw [D.model.cover.elements.length] at ht
  rw [D.card,show 65 = 64+1 by decide,pow_succ']
  exact Nat.mul_le_mul hk ht

theorem lower_dimension {r : ℕ} (hl : 2^(sectionBits r) < Nat.card T)
    (hn : n ≤ 32*r) : r^3 ≤ (32*D.model.dimension)^4 := by
  have hs : sectionBits r < Nat.clog 2 (Nat.card T) :=
    lt_of_not_ge fun h => hl.not_ge ((Nat.le_pow_clog (by decide) _).trans
      (Nat.pow_le_pow_right (by decide) h))
  apply column_power
  exact hs.trans_le (D.lower.trans ((Nat.mul_le_mul_left D.model.dimension hn).trans_eq
    (by ring)))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

