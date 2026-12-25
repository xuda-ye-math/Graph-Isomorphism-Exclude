module

public import GIReduce.LogSquared.Positions.TreeDualRootFaithful

@[expose] public section

/-!
# A faithful family requires no small-section or central-kernel premise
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

/-- Input to the named-position comparison. The passive permutation is
supplied separately. No small-section bound is required on the active groups. -/
structure RootFamily (p r : ℕ) where
  I : Type
  [fin : Fintype I]
  [eq : DecidableEq I]
  T : I → Type
  [group : ∀ i, Group (T i)]
  [points : ∀ i, Fintype (T i)]
  [equal : ∀ i, DecidableEq (T i)]
  L : Local T
  [fields : ∀ i, Finite (L.E i)]
  prime : ∀ i, CharP (L.E i) p
  faithful : ∀ i, Function.Injective (Test.matrix (L.act i))
  count : Fintype.card I + 1 ≤ 2^r
  width : ∀ i, L.bits i ≤ r

attribute [instance] RootFamily.fin RootFamily.eq RootFamily.group RootFamily.points
  RootFamily.equal RootFamily.fields

variable {p r : ℕ} (A : RootFamily p r)

def RootFamily.widthSum := ∑ i, A.L.bits i
def RootFamily.amount := ∑ i, Nat.clog 2 (Nat.card (A.T i))
def RootFamily.score := ∑ i, finrank (A.L.E i) (A.L.V i) * A.L.bits i

theorem RootFamily.total : A.widthSum ≤ Fintype.card A.I * r := by
  simpa [RootFamily.widthSum] using (Finset.sum_le_sum (s := Finset.univ) (f := A.L.bits)
    (g := fun _ => r) (fun i _ => A.width i))

theorem RootFamily.dim_le (i : A.I) : finrank (A.L.E i) (A.L.V i) ≤ r :=
  (Nat.le_mul_of_pos_right _ (Nat.clog_pos (by decide : 1 < 2)
    (Finite.one_lt_card (α := A.L.E i)))).trans (A.width i)

theorem RootFamily.score_bound : A.score ≤ r * A.widthSum := by
  rw [RootFamily.widthSum,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (A.dim_le i)

theorem RootFamily.order_term (i : A.I) :
    Nat.clog 2 (Nat.card (A.T i)) ≤ finrank (A.L.E i) (A.L.V i) * A.L.bits i :=
  faithful_charge _ (A.faithful i)

theorem RootFamily.order_bound : A.amount ≤ A.score :=
  Finset.sum_le_sum fun i _ => A.order_term i

theorem RootFamily.period (i : A.I) : Periods (A.T i) (2^(33 * A.L.bits i)) := by
  intro g
  obtain ⟨n,hn,hb,he⟩ := faithful_action_periods _ (A.faithful i) g
  exact ⟨n,hn,hb.trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by decide : 0 < 33))),he⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

