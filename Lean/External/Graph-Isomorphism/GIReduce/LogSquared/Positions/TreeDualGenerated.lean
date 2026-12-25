module

public import GIReduce.LogSquared.Positions.TreeDualCentralizer

@[expose] public section

/-!
# Large quotients on every nontrivial atom of the generated action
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

variable {F V G I : Type} [Field F] [AddCommGroup V] [Module F V] [Group G]
    {A : I → Type} [∀ i, Group (A i)] (τ : ∀ i, A i →* G) (σ : G →* (V ≃ₗ[F] V))

theorem generated_simple [Fintype I] (hg : (⨆ i, (τ i).range) = ⊤) (hi : Irreducible σ) :
    Family.Simple Finset.univ (fun i => σ.comp (τ i)) := by
  intro U hu
  let H : Subgroup G :=
    { carrier := {g | ∀ x, σ g x ∈ U ↔ x ∈ U}
      one_mem' := by simp
      mul_mem' := by
        intro a b ha hb x
        rw [map_mul,mul_apply_eq_comp]
        exact (ha _).trans (hb _)
      inv_mem' := by
        intro a ha x
        simpa using (ha (σ a⁻¹ x)).symm }
  have hle : (⨆ i, (τ i).range) ≤ H := by
    apply iSup_le
    rintro i _ ⟨a,rfl⟩ x
    refine ⟨fun hx => ?_,hu i (Finset.mem_univ _) a x⟩
    have ht : σ (τ i a⁻¹) (σ (τ i a) x) ∈ U := hu i (Finset.mem_univ _) a⁻¹ _ hx
    simpa using ht
  rw [hg] at hle
  exact hi.invariant U fun g x hx => (hle (mem_top g) x).mpr hx

theorem active_component (hg : (⨆ i, (τ i).range) = ⊤) (hn : σ ≠ 1) :
    ∃ i, σ.comp (τ i) ≠ 1 := by
  by_contra! h
  have hle : (⨆ i, (τ i).range) ≤ σ.ker :=
    iSup_le fun i => (MonoidHom.range_le_ker_iff _ _).mpr (h i)
  rw [hg] at hle
  exact hn (MonoidHom.ker_eq_top_iff.mp (top_unique hle))


theorem atom_active (hg : (⨆ i, (τ i).range) = ⊤)
    (hf : ∀ x, (∀ g, σ g x = x) → x = 0)
    (W : Submodule (Family.algebra σ) V) (ha : IsAtom W) :
    ∃ i, (onPart σ W).comp (τ i) ≠ 1 := by
  have hn : onPart σ W ≠ 1 := by
    intro he
    apply ha.1
    apply bot_unique
    intro x hx
    exact hf x fun g => (fixes_iff σ W g).mp (by rw [he]; exact MonoidHom.mem_ker.mpr rfl) x hx
  exact active_component τ _ hg hn

variable [Finite V] {r : ℕ}

theorem atom_large (hg : (⨆ i, (τ i).range) = ⊤)
    (hl : ∀ i, Family.Floor (A i) (2^(sectionBits r)+1))
    (hf : ∀ x, (∀ g, σ g x = x) → x = 0)
    (W : Submodule (Family.algebra σ) V) (ha : IsAtom W) :
    2^(sectionBits r) < Nat.card (onPart σ W).range := by
  obtain ⟨i,hi⟩ := atom_active τ σ hg hf W ha
  refine ((hl i).range _ hi).trans (card_le_of_le ?_)
  rintro _ ⟨a,rfl⟩
  exact ⟨τ i a,rfl⟩

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

