module

public import GIReduce.LogSquared.Positions.TreeDualGenerated
public import GIReduce.LogSquared.Positions.TreeDualInput

@[expose] public section

/-!
# Disjoint support and the group centralizer on the moving space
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

variable {F V G I : Type} [Field F] [AddCommGroup V] [Module F V] [Finite V] [Group G]
    {A : I → Type} [∀ i, Group (A i)] (τ : ∀ i, A i →* G) (σ : G →* (V ≃ₗ[F] V))
    {r : ℕ} (hg : (⨆ i, (τ i).range) = ⊤)
    (hl : ∀ i, Family.Floor (A i) (2^(sectionBits r)+1))
    (hf : ∀ x, (∀ g, σ g x = x) → x = 0) (hw : Nat.card V ≤ 2^r)

include hg hl hf hw

theorem unique_factor [Fintype I]
    (hc : ∀ i j, i ≠ j → ∀ a b, Commute (τ i a) (τ j b))
    (W : Submodule (Family.algebra σ) V) (ha : IsAtom W) :
    ∃! i, (onPart σ W).comp (τ i) ≠ 1 := by
  let f := onPart σ W
  obtain ⟨i,hi⟩ := atom_active τ σ hg hf W ha
  have hir := simple_part σ W ha
  have := hir.nontrivial
  have hs := generated_simple τ f hg hir
  have hcomm : Family.Commuting Finset.univ (fun i => f.comp (τ i)) := by
    intro j _ k _ h a b x
    exact DFunLike.congr_fun ((hc j k h a b).map f).eq x
  have hsize := (Nat.card_le_card_of_injective (W.restrictScalars F).subtype
    (W.restrictScalars F).subtype_injective).trans hw
  exact ⟨i,hi,fun j hj => one_component hs hcomm hsize (fun k _ => hl k)
    (Finset.mem_univ j) (Finset.mem_univ i) hj hi⟩

theorem centralizer_bound [IsSemisimpleModule (Family.algebra σ) V] :
    Nat.card (centralizer (σ.range : Set (V ≃ₗ[F] V)))^r.sqrt ≤ Nat.card V := by
  let C := centralizer (σ.range : Set (V ≃ₗ[F] V))
  have he := end_bound σ hw (atom_large τ σ hg hl hf)
  have hc := Family.card_le_end σ C.subtype (fun g a x =>
    DFunLike.congr_fun (mem_centralizer_iff.mp g.property _ (show σ a ∈ σ.range from
      ⟨a,rfl⟩)).symm x)
  rw [subtype_range] at hc
  exact (Nat.pow_le_pow_left hc _).trans he

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

