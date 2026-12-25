module

public import GIReduce.LogSquared.Positions.LightPick

@[expose] public section

/-!
# A binomial bound paid for by the removed width, including a short last layer
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.Position.Batches.Mixed GI.Tables Module
namespace LightTree
variable {G P ι F : Type} [Group G] [DecidableEq ι] [Field F]
    (w : ι → ℕ) (u : ℕ) (N : Node.{0} G ι P F (Chart.lightCap u))

def paid := (peak w u N + 1) * takeCount w u N

theorem quota_bounds :
    u ≤ quota w u N * (peak w u N + 1)^2 ∧
    quota w u N * (peak w u N + 1)^2 ≤ u + (peak w u N + 1)^2 :=
  roundUp_bounds u (by positivity)

theorem orbit_count (hd : N.degree ≤ u) :
    (seeds w u N).points.length ≤ 2^(4 * paid w u N) := by
  have hs : (seeds w u N).points.toFinset ⊆
      (layer w u N).powersetCard (takeCount w u N) :=
    fun _ h => Finset.mem_powersetCard.mpr (subset_layer w u N _ (List.mem_toFinset.mp h))
  rw [← List.toFinset_card_of_nodup (seeds w u N).distinct]
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_powersetCard]
  rcases le_total (layer w u N).card (quota w u N) with h|h
  · rw [takeCount,min_eq_left h,Nat.choose_self]
    exact Nat.pow_pos (by decide)
  have hb := (Finset.card_le_univ (layer w u N)).trans (hd.trans (quota_bounds w u N).1)
  rw [paid,takeCount,min_eq_right h]
  apply (choose_le hb).trans
  rw [← Nat.mul_assoc, pow_mul 2 _ (quota w u N)]
  apply Nat.pow_le_pow_left
  have hh : peak w u N + 1 ≤ 2^(peak w u N + 1) :=
    (Nat.lt_two_pow_self).le
  refine (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hh 2)).trans ?_
  rw [← pow_mul,show (4:ℕ) = 2^2 from rfl,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem cover_count (hd : N.degree ≤ u) :
    (cover w u N).p.points.length ≤ 2^(4 * paid w u N + Chart.lightCap u ^ 2) := by
  refine (N.enlarge_count _ _).trans ?_
  rw [pow_add,sq (Chart.lightCap u),pow_mul 2 (Chart.lightCap u)]
  apply Nat.mul_le_mul (orbit_count w u N hd)
  have he : N.degree+1 ≤ u+2 := by omega
  exact Nat.pow_le_pow_left (he.trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
    (Nat.pow_le_pow_right (by decide) (Nat.le_self_pow (by decide : 2 ≠ 0) _)))) _

end LightTree

end Mixed
end GI.LogSquared.Positions
end

