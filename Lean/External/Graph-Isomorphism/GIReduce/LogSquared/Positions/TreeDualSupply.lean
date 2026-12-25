module

public import GIReduce.LogSquared.Positions.TreeDualTagged

@[expose] public section

/-!
# Install the paired actions on the selected original-field summands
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

omit [Finite F] [∀ i, IsSimpleGroup (T i)] in
theorem atom_width (hw : finrank F V * Nat.clog 2 (Nat.card F) ≤ r) (i : I) :
    finrank F ((w.W i).restrictScalars F) * Nat.clog 2 (Nat.card F) ≤ r := by
  let _ : Module.Finite F V := Module.Finite.of_finite
  exact (Nat.mul_le_mul_right _ ((w.W i).restrictScalars F).finrank_le).trans hw

theorem atom_tagged (hg : (⨆ i, (D i).L) = ⊤) (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i))
    (hz : p.ker ≤ center G) (hw : finrank F V * Nat.clog 2 (Nat.card F) ≤ r)
    (i : I) {b n : ℕ} (C : NaturalCover (T i) b n) :
    ∃ d : Tagged (T i) F ((w.W i).restrictScalars F) b n r,
      d.pair.model = C ∧ ∃ u : (D i).L →* d.pair.H, Surjective u ∧
        (∀ x, d.pair.q (u x) = (D i).proj x) ∧
        ∀ a x, d.pair.first a = u x → d.ψ a = onPart σ (w.W i) x.val := by
  have := w.nontrivial σ _ i
  have ho := w.project_onto σ _ (by simpa using hg) i
  obtain ⟨q,hq,hc,he⟩ := descend (D i) _ ho hz
  refine ⟨tagged (F := F) (V := ↥((w.W i).restrictScalars F)) q hq hc C (w.irreducible σ _ i) (hl i) (atom_width σ D w hw i),
    rfl,w.project σ _ i,ho,he,?_⟩
  intro a x h
  exact congrArg (w.image σ _ i).subtype h

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

