module

public import GIReduce.LogSquared.Positions.TreeDualIrreducible
public import GITheory.Group.Linear.Clifford.Primitive

@[expose] public section

/-!
# A simple submodule of the generated algebra gives an irreducible group image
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
open Module

variable (W : Submodule (Family.algebra σ) V)

theorem closed : Family.Invariant (G := fun _ : Unit => G) Finset.univ
    (fun _ => σ) (W.restrictScalars F) :=
  fun _ _ a _ hx => W.smul_mem (Family.op σ a) hx

abbrev onPart := (closed σ W).restrict ()

theorem fixes_iff (g : G) :
    g ∈ (onPart σ W).ker ↔ ∀ x ∈ W, σ g x = x := by
  rw [MonoidHom.mem_ker]
  constructor
  · intro he x hx
    have h := (closed σ W).restrict_apply (Finset.mem_univ ()) g ⟨x,hx⟩
    unfold onPart at he
    rw [he] at h
    exact h.symm
  intro he
  apply LinearEquiv.ext
  intro x
  apply Subtype.ext
  exact ((closed σ W).restrict_apply (Finset.mem_univ ()) g x).trans (he _ x.property)

theorem simple_part (ha : IsAtom W) : Irreducible (onPart σ W) := by
  have hn : W.restrictScalars F ≠ ⊥ := by
    intro h
    apply ha.1
    exact Submodule.restrictScalars_injective F _ _
      (h.trans (Submodule.restrictScalars_bot F _ _).symm)
  refine ⟨Submodule.nontrivial_iff_ne_bot.mpr hn,?_⟩
  intro U hu
  let f := (W.restrictScalars F).subtype
  have hf := Submodule.map_injective_of_injective (W.restrictScalars F).subtype_injective
  obtain ⟨Y,hy⟩ := Clifford.invariant_algebra (σ := σ) (U.map f) (by
    rintro g _ ⟨x,hx,rfl⟩
    exact ⟨_,hu g x hx,(closed σ W).restrict_apply (Finset.mem_univ ()) g x⟩)
  have hle : Y ≤ W := by
    change Y.restrictScalars F ≤ W.restrictScalars F
    rw [hy]
    exact (W.restrictScalars F).map_subtype_le _
  rcases hle.eq_or_lt with h|h
  · right
    apply hf
    rw [← hy,h]
    exact (W.restrictScalars F).map_subtype_top.symm
  left
  apply hf
  rw [← hy,ha.2 _ h,Submodule.restrictScalars_bot,Submodule.map_bot]

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

