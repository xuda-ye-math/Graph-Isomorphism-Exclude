module

public import GIReduce.LogSquared.Positions.TreePassiveRoundHistory

@[expose] public section

/-!
# Transfer the screened weight bound to each recorded list of children
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree GI.LogSquared.Models
variable {p ℓ t W j a b k q : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable {K : PanelKit p} {v : Instance p Y z}
    {g : Task (named v.P.L v.q.incl) (perm v.q.incl) z.t}
    (ht : 0 < t) (go : RoundSolver (panelEncoding p ℓ) (pairRate 1) t W (j+1))
    (m : History p ℓ t W (j+1)) (u : Visit K ℓ t W j a v g)

def History.Paid (main : CFSG) (k : ℕ) (m : History p ℓ t W j) :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits} (v : Instance p Y z)
    (hs : Group.IsSolvable (perm v.q.incl).toPerm.range) (U : Bases v)
    (s : 0 < v.d → PanelState p ℓ v.P) (r : InRound t (pairRate 1) W j v.P)
    (h8 : j = 8 → v.active ≤ (pairRate 1 * Named.orderRate)^8 * W)
    {a b d E q : ℕ}, 0 < v.d → (∀ hp, (s hp).radius = a) →
    v.P.widthSum ≤ b → z.r ≤ d → v.area ≤ q → AllowsChanges k a b d E q →
    Recorded main E k ⟨q,v.weight 0,m v hs U s r h8 a⟩

variable {d E : ℕ}

private theorem pay_weight {x w n c b E v : ℕ}
    (hc : c ≤ b) (he : x*b + 4*(w*b) ≤ E) (hv : n^2 ≤ v) :
    n^2 * 2^(x*c + 0 + 4*(w*c)) ≤ 2^E * v := by
  rw [add_zero,mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide)
    ((Nat.add_le_add (Nat.mul_le_mul_left _ hc)
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hc))).trans he)) hv

theorem Visit.issued_weight (hw : v.P.widthSum ≤ b)
    (hc : AllowsChanges (k+1) a b d E q) :
    ((u.issued ht go m q).map Census.weight).sum ≤ 2^E * v.weight 0 := by
  rw [Visit.issued,List.map_map]
  refine (change_weight_sum u.input u.change 0 (u.responses ht go)).trans ?_
  exact pay_weight hw hc.1 (v.squared 0)

theorem Visit.issued_half (x : Census) (hx : x ∈ u.issued ht go m q) :
    2*x.mass ≤ q := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hx
  exact Nat.mul_div_le q 2

end Passive

end Mixed
end GI.LogSquared.Positions
end
