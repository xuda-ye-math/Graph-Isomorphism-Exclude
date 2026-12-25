module

public import GIReduce.LogSquared.Positions.TreePassiveRoundFixedPrice
public import GIReduce.LogSquared.Positions.TreePassiveRoundPaidRounds

@[expose] public section

/-!
# Charge positive frame entries and last-round calls under a common bound
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}
open FrameTree.Levels
variable (K : PanelKit p) (ht : 0 < t) (v : Instance p Y z)
    (hs : Group.IsSolvable (perm v.q.incl).toPerm.range) (U : Bases v)
    (s : 0 < v.d → PanelState p ℓ v.P) (r : InRound t (pairRate 1) W j v.P)
    (h8 : j = 8 → v.active ≤ (pairRate 1 * Named.orderRate)^8 * W)
    (hj : j+k = 8)

def historyRate (k a B D : ℕ) :=
  fixedRate Test.familyCap (max B (areaAllowance k)) (weightRate k a) k + D

theorem observed_price {B D : ℕ} (hp : 0 < v.d) (rad : ∀ h, (s h).radius = a)
    (hw : v.P.widthSum ≤ W) (ha : v.area ≤ B*z.r^2*W)
    (hm : v.weight 0 ≤ v.d^2 * 2^(D*W)) :
    let l := (observed K ht v hs U s r h8 hj a).2
    let price := v.d^2 * 2^(historyRate k a B D * (W+z.r^2))
    squares l ≤ price ∧ l.length ≤ price := by
  let q := max B (areaAllowance k) * z.r^2 * W
  have hq : v.area ≤ q := ha.trans (Nat.mul_le_mul_right _
    (Nat.mul_le_mul_right _ (le_max_left _ _)))
  have hc : AllowsChanges k a W z.r (weightRate k a * W) q :=
    allows_changes le_rfl (Nat.mul_le_mul_right _
      (Nat.mul_le_mul_right _ (le_max_right _ _)))
  have h := history_paid (ℓ := ℓ) (W := W) K ht k j hj v hs U s r h8 hp rad hw le_rfl hq hc
  exact h.fixed_count (s hp).window.positive (le_refl q) le_rfl hm

end Passive

end Mixed
end GI.LogSquared.Positions
end

