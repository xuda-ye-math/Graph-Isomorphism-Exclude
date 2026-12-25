module

public import GIReduce.LogSquared.Positions.TreeDualUniform

@[expose] public section

/-!
# The full outer charge for the selected original-field summands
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
    (σ : G →* (V ≃ₗ[F] V))

variable {I Q : Type} [Group Q] {p : G →* Q} {T : I → Type} [∀ i, Group (T i)]
    [∀ i, IsSimpleGroup (T i)] {f : ∀ i, T i →* Q} (D : ∀ i, Lift p (f i)) {r : ℕ}

open Module GI.LogSquared.Models Function
variable [Finite V] [Finite F] (w : Chosen σ (fun i : I => (D i).L.subtype) r)

variable [Fintype I] [∀ i, Finite (T i)] [∀ i, Group.IsPerfect (T i)]

include w in
theorem allowance (main : CFSG) (hg : (⨆ i, (D i).L) = ⊤) (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i))
    (hz : p.ker ≤ center G) (hr : 0 < r) (hw : inheritedWidth F V ≤ r) :
    outerPrice T ^ r.sqrt ≤ 2^(outerRate outerExponent * inheritedWidth F V) := by
  let m := fun i => finrank F ((w.W i).restrictScalars F)
  let a := Nat.clog 2 (Nat.card F)
  have hp : 0 < a := Nat.clog_pos (by decide) Finite.one_lt_card
  have hs : (∑ i, m i * a) ≤ inheritedWidth F V := by
    rw [← Finset.sum_mul]
    exact Nat.mul_le_mul_right a (rank_budget σ w.W (w.independent _ _))
  have hd : ∀ i, r^3 ≤ (m i * a)^4 :=
    fun i => (w.large i).trans (Nat.pow_le_pow_left (Nat.le_mul_of_pos_right _ hp) _)
  refine le_trans (outer_cost (T := T) (c := outerExponent) hr hd (hs.trans hw) ?_)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hs))
  intro i
  have := w.nontrivial σ _ i
  have ho := w.project_onto σ _ (by simpa using hg) i
  obtain ⟨q,hq,_,_⟩ := descend (D i) _ ho hz
  have he := image_degree (F := F) (V := ↥((w.W i).restrictScalars F)) q hq
  exact uniform_price main (hl i) (atom_width σ D w hw i) (hd i) he (space_bits F _)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

