module

public import GIReduce.LogSquared.Positions.TreeDualNames

@[expose] public section

/-!
# Sum the outer action and factor permutation bills on the same inherited widths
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

open GI.Simple GI.LogSquared.Models
variable {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    {r c : ℕ} {w : I → ℕ}

def outerRate (c : ℕ) := 32 + 1024*c

theorem outer_cost (hr : 0 < r) (hl : ∀ i, r^3 ≤ (w i)^4)
    (hw : (∑ i, w i) ≤ r)
    (ha : ∀ i, Nat.card (Outer (T i)) ^ r.sqrt ≤ 2^(1024*c*w i)) :
    outerPrice T ^ r.sqrt ≤ 2^(outerRate c * ∑ i, w i) := by
  have hn := name_count hr hl hw
  rw [outerPrice,← Finset.prod_pow,Finset.mul_sum,← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod
  intro i _
  rw [mul_pow,outerRate,add_mul,pow_add]
  exact Nat.mul_le_mul (name_cost hr hn (hl i)) (ha i)

theorem field_charge {L : Type} [Group L] {p n b : ℕ} (D : Paired L p n)
    (h : Price D b r) (ho : Nat.card (Outer L) ≤ Nat.card D.model.field^c) :
    Nat.card (Outer L)^r.sqrt ≤ 2^(1024*c*b) := by
  have hd := sqrt_dimension h.dimension
  have hs : r.sqrt * Nat.clog 2 (Nat.card D.model.field) ≤ 1024*b := by
    refine (Nat.mul_le_mul_right _ hd).trans ?_
    rw [mul_assoc,D.model.cost]
    have := h.natural
    omega
  refine (Nat.pow_le_pow_left (ho.trans
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)) _).trans ?_
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (show _ = r.sqrt * Nat.clog 2 (Nat.card D.model.field) * c by ring).le.trans
    ((Nat.mul_le_mul_right c hs).trans_eq (by ring))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

