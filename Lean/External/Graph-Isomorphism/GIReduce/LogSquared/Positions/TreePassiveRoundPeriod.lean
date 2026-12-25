module

public import GIReduce.LogSquared.Positions.TreePassiveRoundTable

@[expose] public section

/-!
# Bound element orders independently of the full paired group order
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.LogSquared.Models Function Subgroup Discrepancy
variable {T : Type} [Group T] {p w : ℕ}
variable (D : Paired T p w)

def Paired.KernelBound (k : ℕ) :=
  Nat.card D.q.ker ≤ Nat.card D.model.field ^ (D.model.dimension*k)

theorem Paired.period {k : ℕ} (h : D.KernelBound k) :
    Periods D.position (2^((k+1)*w)) := by
  let _ := D.firstTable
  let _ := D.secondTable
  have he := faithful_periods D.model.cover.matrix D.model.cover.faithful
  rw [D.model.cover.dimension,D.model.cost] at he
  intro x
  obtain ⟨n,hn,hb,hm⟩ := he (D.second x)
  let y : D.second.ker := ⟨x^n,MonoidHom.mem_ker.mpr ((map_pow D.second x n).trans hm)⟩
  refine ⟨n * orderOf y,Nat.mul_pos hn (orderOf_pos y),?_,?_⟩
  · have hl : orderOf y ≤ Nat.card D.q.ker :=
      (Nat.le_of_dvd Nat.card_pos (orderOf_dvd_natCard y)).trans_eq
        (Nat.card_congr D.kernelEquiv)
    have hw : Nat.card D.model.field ^ D.model.dimension ≤ 2^w := by
      conv_rhs => rw [← D.model.cost,mul_comm,pow_mul]
      exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _
    have hq : orderOf y ≤ (2^w)^k :=
      hl.trans (h.trans (by rw [pow_mul]; exact Nat.pow_le_pow_left hw _))
    rw [mul_comm (k+1),pow_mul,pow_succ,mul_comm ((2^w)^k)]
    exact Nat.mul_le_mul hb hq
  · rw [pow_mul]
    exact congrArg Subtype.val (pow_orderOf_eq_one y)

theorem Paired.small {b : ℕ} (h : Small b T) : Small b D.position := by
  have ha : IsMulCommutative D.simple.ker :=
    le_centralizer_iff_isMulCommutative.mp
      (D.central_simple.trans (center_le_centralizer _))
  exact Small.extension D.simple Small.of_solvable h

end Passive

end Mixed
end GI.LogSquared.Positions
end

