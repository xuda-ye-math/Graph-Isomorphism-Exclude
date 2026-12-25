module

public import GIReduce.LogSquared.Positions.TreePassiveRoundWidths

@[expose] public section

/-!
# Choose a common width and index length for the next frame
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree Subgroup
variable {p k b : ℕ} [Fact p.Prime] {Y Q I : Type} {z : Limits}
    (v : Instance p Y z) [Group Q] (q : v.q.H →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    [Fintype I] [DecidableEq I] (ι : I → Index P) (hi : Injective ι)
    [∀ i, DecidableEq (simpleType P (ι i))] {w : I → ℕ}
    (D : ∀ i, Paired (simpleType P (ι i)) p (w i))
    (h : ∀ i, (D i).KernelBound k)

variable [Fintype Y] (main : CFSG) (gap : Gap (named v.P.L v.q.incl) ⊤ z.t)

def nextRadius (r : ℕ) := 32*r + widthRate + 1

theorem Panel.total_width (A : Panel z) : A.widthSum ≤ 2^z.r * z.r := by
  have he := Finset.sum_le_sum (s := Finset.univ) fun i _ => A.width i
  rw [Finset.sum_const,Finset.card_univ,smul_eq_mul] at he
  exact he.trans (Nat.mul_le_mul_right _ ((Nat.le_succ _).trans A.count))

theorem Paired.width_pos {T : Type} [Group T] {d f : ℕ} (B : Paired T d f) :
    0 < f := by
  have hd := B.model.sizes.dimension
  exact B.model.cost ▸ Nat.mul_pos (by omega)
    (Nat.clog_pos (by decide) Finite.one_lt_card)

theorem index_radius {m r : ℕ} (hm : m ≤ widthRate * (2^r * r)) :
    m + 1 ≤ 2^(nextRadius r) := by
  have h : m ≤ 2^(widthRate+(r+r)) := by
    rw [pow_add,pow_add]
    exact hm.trans (Nat.mul_le_mul Nat.lt_two_pow_self.le
      (Nat.mul_le_mul_left _ Nat.lt_two_pow_self.le))
  have e : m < 2^(widthRate+(r+r)+1) := by
    rw [pow_succ]
    have := Nat.pow_pos (n := widthRate+(r+r)) (by decide : 0 < 2)
    omega
  exact e.trans_le (Nat.pow_le_pow_right (by decide) (by unfold nextRadius; omega))

omit [DecidableEq I] [∀ i, DecidableEq (simpleType P (ι i))] in
include q hq P ι hi D main gap in
theorem retained_count : Fintype.card I + 1 ≤ 2^(nextRadius z.r) := by
  have H := (retained_width v q hq P ι hi D main gap).2
  have hl : Fintype.card I ≤ ∑ i, w i := by
    simpa using Finset.sum_le_sum (s := Finset.univ) (f := fun _ => 1) (g := w)
      fun i _ => (D i).width_pos
  exact index_radius (hl.trans (H.trans (Nat.mul_le_mul_left _ v.P.total_width)))

end Passive

end Mixed
end GI.LogSquared.Positions
end

