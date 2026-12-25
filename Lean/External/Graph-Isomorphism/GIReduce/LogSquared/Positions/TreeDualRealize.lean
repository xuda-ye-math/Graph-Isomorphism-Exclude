module

public import GIReduce.LogSquared.Positions.TreeDualPieces

@[expose] public section

/-!
# Realize all potential occurrences before the diagonal choice
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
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
    {p : E →* ∀ i, T i} {r : ℕ} [Group.IsPerfect E] [Finite F]
local notation "τ" => σ.comp E.subtype

open GI.LogSquared.Models
variable {p₀ : ℕ} [CharP F p₀] {n : I → ℕ} (C : ∀ i, NaturalCover (T i) p₀ (n i))

include C in
omit [∀ i, Finite (T i)] in
theorem pieces_exist (hi : Function.Injective σ)
    (ho : Function.Surjective p) (hz : p.ker ≤ center E)
    (hl : ∀ i, 2^(sectionBits r) < Nat.card (T i)) (hw : inheritedWidth F V ≤ r) :
    ∃ d : ∀ i, Piece (T i) p₀ r,
      inheritedWidth F (stationary τ) + (∑ i, (d i).width) ≤ inheritedWidth F V ∧
      (∀ i, (d i).n = n i) ∧
      (∀ i, (d i).F = F) ∧
      (∀ i, (⟨(d i).n,(d i).tag.pair.model⟩ : Σ m, NaturalCover (T i) p₀ m) =
        ⟨n i,C i⟩) := by
  classical
  let _ : Module.Finite F V := Module.Finite.of_finite
  let D := fun i => Classical.choice (axes_exist ho i)
  have hg := axes_generate hz D
  obtain ⟨w,hw'⟩ := (select_atoms σ E D hi hz hl hw).2
  have hm : inheritedWidth F (moving τ) ≤ r :=
    (Nat.mul_le_mul_right _ (moving τ).finrank_le).trans hw
  choose a ha using fun i => atom_tagged (active τ) D w hg hl hz hm i (C i)
  let d (i : I) : Piece (T i) p₀ r :=
    { F := F, V := ↥((w.W i).restrictScalars F), n := n i, tag := a i }
  exact ⟨d,hw' (Function.Embedding.refl I),fun _ => rfl,fun _ => rfl,
    fun i => congrArg (Sigma.mk (n i)) (ha i).1⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

