module

public import GIReduce.LogSquared.Positions.LightPrice

@[expose] public section

/-!
# The overhead falls at every child even when a width is exhausted early
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.Position.Batches.Mixed GI.Tables Module
namespace LightTree
variable {G P ι F : Type} [Group G] [DecidableEq ι] [Field F]
    (w : ι → ℕ) (u : ℕ) (N : Node.{0} G ι P F (Chart.lightCap u))
open Chart GI.Position.BudgetTest

structure Good : Prop where
  positive : 0 < u
  degree : N.degree ≤ u
  width : ∀ x, w (N.A.color x) < Nat.clog 2 (u+2)

def potential := (14 + leafScale) * mass w u N + seedFee u * remaining w u N
def expense := 14 * paid w u N + seedFee u

variable (h : Good w u N)

include h in
theorem peak_le : peak w u N + 1 ≤ Nat.clog 2 (u+2) := by
  have hp : 0 < Nat.clog 2 (u+2) := Nat.clog_pos (by decide) (by omega)
  have hh : peak w u N ≤ Nat.clog 2 (u+2) - 1 :=
    Finset.sup_le (fun x _ => Nat.le_sub_one_of_lt (h.width x))
  omega

include h in
theorem potential_le :
    potential w u N ≤ (14 + leafScale) * mass w u N + leafScale * u := by
  have he : remaining w u N ≤ Nat.clog 2 (u+2) := Finset.sup_le (fun x _ => h.width x)
  exact Nat.add_le_add_left ((Nat.mul_le_mul_left (seedFee u)
    (he.trans (Nat.le_self_pow (by decide : 2 ≠ 0) _))).trans (seedFee_le u h.positive)) _

include h in
theorem full_fee (hk : quota w u N ≤ (layer w u N).card) :
    seedFee u ≤ leafScale * paid w u N := by
  have hw : (peak w u N + 1)^2 ≤ lightCap u := Nat.pow_le_pow_left (peak_le w u N h) _
  have hq := (quota_bounds w u N).1.trans (Nat.mul_le_mul_left _ hw)
  apply Nat.le_of_mul_le_mul_right _ (lightCap_pos u)
  refine (seedFee_le u h.positive).trans ?_
  rw [Nat.mul_assoc,paid,takeCount,min_eq_right hk]
  exact Nat.mul_le_mul_left _ (hq.trans
    (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))

private theorem decrease_money {m n a b p k c : ℕ} (hm : n + p ≤ m) (ha : b ≤ a)
    (hd : b + 1 ≤ a ∨ c ≤ k * p) :
    (14+k)*n + c*b + (14*p+c) ≤ (14+k)*m + c*a := by
  rcases hd with hd|hd
  · have ht := Nat.mul_le_mul_left c hd
    rw [mul_add,mul_one] at ht
    nlinarith
  · nlinarith

include h in
theorem cut_drop (B : Finset N.X) (hb : B ∈ (cover w u N).p.points) :
    (14+leafScale) * (∑ x : N.A.kept B, (w (N.A.color x.val) + 1)) +
      seedFee u * (Finset.univ.sup (fun x : N.A.kept B => w (N.A.color x.val) + 1)) +
      expense w u N ≤ potential w u N := by
  refine decrease_money (mass_cut w u N B hb) (Finset.sup_le (fun x _ =>
    Finset.le_sup (f := fun y => w (N.A.color y) + 1) (Finset.mem_univ x.val))) ?_
  exact (le_total _ _).imp (drops w u N B hb) (full_fee w u N h)

end LightTree

end Mixed
end GI.LogSquared.Positions
end

