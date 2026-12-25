module

public import GIReduce.LogSquared.Positions.TreeDualQuiet

@[expose] public section

/-!
# Every visible component is detected by a simple submodule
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

variable (W : Submodule (Family.algebra σ) V) (i : I)

theorem invisible_iff :
    (onPart σ W).comp (τ i) = 1 ↔ W.restrictScalars F ≤ stationary (σ.comp (τ i)) := by
  constructor
  · intro he x hx g
    exact (fixes_iff σ W (τ i g)).mp (MonoidHom.mem_ker.mpr (DFunLike.congr_fun he g)) x hx
  intro hs
  apply MonoidHom.ext
  intro g
  exact MonoidHom.mem_ker.mp ((fixes_iff σ W (τ i g)).mpr fun x hx => hs hx g)

theorem detected_atom [Finite V] [IsSemisimpleModule (Family.algebra σ) V]
    (hv : σ.comp (τ i) ≠ 1) :
    ∃ W : Submodule (Family.algebra σ) V, IsAtom W ∧ (onPart σ W).comp (τ i) ≠ 1 := by
  by_contra! h
  have ht : (⊤ : Submodule (Family.algebra σ) V).restrictScalars F ≤ stationary (σ.comp (τ i)) := by
    apply extend_atoms σ (fun U => U.restrictScalars F ≤ stationary (σ.comp (τ i)))
    · rw [Submodule.restrictScalars_bot]
      exact bot_le
    intro X Y hx hy _
    rw [Submodule.restrictScalars_sup]
    exact sup_le hx ((invisible_iff σ τ Y i).mp (h Y hy))
  apply hv
  apply MonoidHom.ext
  intro g
  exact LinearEquiv.ext fun x => ht (show x ∈ (⊤ : Submodule (Family.algebra σ) V)
    from Submodule.mem_top) g

theorem chosen_independent (U : I → Submodule (Family.algebra σ) V) (ha : ∀ i, IsAtom (U i))
    (hd : ∀ i, (onPart σ (U i)).comp (τ i) ≠ 1)
    (hu : ∀ i j, i ≠ j → (onPart σ (U i)).comp (τ j) = 1) :
    iSupIndep U := by
  apply iSupIndep_def.mpr
  intro j
  apply (ha j).not_le_iff_disjoint.mp
  intro he
  apply hd j
  rw [invisible_iff]
  apply le_trans (show (U j).restrictScalars F ≤
    (⨆ i, ⨆ _ : i ≠ j, U i).restrictScalars F from fun _ hx => he hx)
  simp only [Submodule.restrictScalars_iSup]
  exact iSup_le fun i => iSup_le fun hn => (invisible_iff σ τ (U i) j).mp (hu i j hn)

end DualAxis
end Passive

end Mixed
end GI.LogSquared.Positions
end

