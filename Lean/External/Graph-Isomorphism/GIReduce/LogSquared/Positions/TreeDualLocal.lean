module

public import GIReduce.LogSquared.Positions.TreeDualAllowance

@[expose] public section

/-!
# The local inner index and center charge on the original representation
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

variable {F V G : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    (σ : G →* (V ≃ₗ[F] V)) (E : Subgroup G) [E.Normal]

variable [Finite V] [Finite G] [IsSemisimpleModule (Family.algebra σ) V]
    {I : Type} [Fintype I] {T : I → Type} [∀ i, Group (T i)]
    [∀ i, IsSimpleGroup (T i)] [∀ i, Group.IsPerfect (T i)] [∀ i, Finite (T i)]
    {p : E →* ∀ i, T i} {f : ∀ i, T i →* ∀ j, T j} (D : ∀ i, Lift p (f i)) {r : ℕ}
local notation "τ" => σ.comp E.subtype

open GI.LogSquared.Models

theorem local_bound [Finite F] (main : CFSG) (hi : Function.Injective σ)
    (ho : Function.Surjective p) (hz : p.ker ≤ center E)
    (hg : (⨆ i, (D i).L) = ⊤) (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i))
    (hc : ∀ i j, i ≠ j → ∀ x y, f i x * f j y = f j y * f i x)
    (hr : 0 < r) (hw : inheritedWidth F V ≤ r) :
    ((innerPreimage σ E).index * Nat.card (center E)) ^ r.sqrt ≤
      2^((2 + outerRate outerExponent) * inheritedWidth F (moving τ)) := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  have hw' : inheritedWidth F (moving τ) ≤ r :=
    (Nat.mul_le_mul_right _ (moving τ).finrank_le).trans hw
  have hb := (space_bits F V).trans (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨w⟩ := inherit_exists σ E D hi hg hl hb hz hc
  have ha' := allowance (active τ) D w main hg hl hz hr hw'
  obtain ⟨h1,h2⟩ := removal σ E D hi ho hz hg hl hb
  have hm : Nat.card (moving τ) ≤ 2^inheritedWidth F (moving τ) := space_bits F _
  rw [mul_pow]
  refine (Nat.mul_le_mul (h1.trans (Nat.mul_le_mul hm ha')) (h2.trans hm)).trans ?_
  rw [← pow_add,← pow_add]
  exact le_of_eq (congrArg (fun k : ℕ => 2^k) (by ring))

theorem cost_bits {m r k : ℕ} (h : m^r ≤ 2^k) : r * Nat.clog 2 m ≤ 2*k := by
  by_cases hm : 1 < m
  · simpa only [show Nat.clog 2 2 = 1 by decide,Nat.mul_one] using log_budget hm h
  rw [Nat.clog_of_right_le_one (le_of_not_gt hm),mul_zero]
  exact Nat.zero_le _

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

