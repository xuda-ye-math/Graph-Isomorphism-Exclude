module

public import GIReduce.LogSquared.Positions.TreeDualChoice

@[expose] public section

/-!
# The detecting component fills the whole image on its atom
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

variable {I : Type} {A : I → Type} [∀ i, Group (A i)] (τ : ∀ i, A i →* G)

variable {r : ℕ} (w : Chosen σ τ r)

abbrev Chosen.image (i : I) := (onPart σ (w.W i)).range

abbrev Chosen.project (i : I) :=
  (onPart σ (w.W i)).rangeRestrict.comp (τ i)

theorem Chosen.project_onto (hg : (⨆ i, (τ i).range) = ⊤) (i : I) :
    Function.Surjective (w.project σ τ i) := by
  let u := (onPart σ (w.W i)).rangeRestrict
  let H := (w.project σ τ i).range
  have hle : (⨆ j, (τ j).range) ≤ H.comap u := by
    apply iSup_le
    rintro j _ ⟨a,rfl⟩
    by_cases he : i = j
    · subst j
      exact ⟨a,rfl⟩
    have hv : u (τ j a) = 1 := Subtype.ext (DFunLike.congr_fun (w.alone i j he) a)
    exact (show u (τ j a) ∈ H by rw [hv]; exact H.one_mem)
  rw [hg] at hle
  intro y
  obtain ⟨x,rfl⟩ := (onPart σ (w.W i)).rangeRestrict_surjective y
  exact hle (mem_top x)

theorem Chosen.irreducible (i : I) : Irreducible (w.image σ τ i).subtype :=
  (simple_part σ _ (w.atom i)).range

theorem Chosen.nontrivial (i : I) : Nontrivial (w.image σ τ i) := by
  by_contra! hn
  apply w.detects i
  exact MonoidHom.ext fun x => congrArg Subtype.val
    (Subsingleton.elim (w.project σ τ i x) (1 : w.image σ τ i))

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

