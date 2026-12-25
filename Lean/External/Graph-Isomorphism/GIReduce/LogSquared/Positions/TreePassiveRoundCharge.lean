module

public import GIReduce.LogSquared.Positions.TreePassiveRoundBudget

@[expose] public section

/-!
# The actual retained index is singly exponential in total width
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module
open GI.Vector.Source Function GI.Abelian.Heavy RadicalFree
variable {G Q : Type} [Group G] [Group Q] (q : G →* Q) (hq : Surjective q)
    (P : ∀ M : minima Q, Power M) [Fintype (minima Q)]
    (omitSet : Finset (Index P))
open Subgroup

variable {I : Type} [Fintype I] (A : Named G I) (t : ℕ)
    [Finite G] [∀ i, Finite (A.E i)] (main : CFSG)
    (h : Gap A ⊤ t) {r : ℕ} (hw : ∀ i, A.width i ≤ r)

include hq main h hw in
theorem retained_charge [Finite Q] [Group.IsSolvable q.ker] (hr : RadicalFree Q)
    {a c : ℕ} (ht : 0 < t) (hradius : r ≤ a*t^8)
    (alt : Finset (Index P)) (ha : alt ⊆ omitSet)
    (m : alt → ℕ) (hm : ∀ i, 5 ≤ m i)
    (e : ∀ i : alt, alternatingGroup (Fin (m i)) ≃* simpleType P i.val)
    [DecidableEq (Index P)] (hp : priced P (omitSet \ alt) c r) :
    Nat.clog 2 (retained q P omitSet).index ≤ indexRate a c * ∑ i, A.width i := by
  have hx := close_budget ht hradius
    (priced_loss q hq P (omitSet \ alt) A t main h hw hp)
    (alternating_loss q hq P alt A t main h hw hr m hm e)
    (index_cost A t q hq P main h hw hr)
  rw [loss_eq,loss_eq,Finset.sum_sdiff ha,← loss_eq] at hx
  exact (Nat.clog_le_of_le_pow (retained_cap q hq P omitSet)).trans hx

variable [∀ i, DecidableEq (simpleType P i)] (screen : G → Bool)
    (ok : ∀ g, screen g ↔ g ∈ layer q P)

def retainTest (g : G) : Bool :=
  if h : screen g then decide (omitted q P omitSet ⟨g,(ok g).mp h⟩ = 1) else false

omit [Finite G] in
theorem retainTest_ok (g : G) :
    retainTest q P omitSet screen ok g ↔ g ∈ retained q P omitSet := by
  unfold retainTest
  split
  · rename_i h
    rw [decide_eq_true_eq,retained_iff q P omitSet ((ok g).mp h)]
  · rename_i h
    exact iff_of_false (by decide) (fun hg => h ((ok g).mpr (retained_le q P omitSet hg)))

end Passive

end Mixed
end GI.LogSquared.Positions
end

