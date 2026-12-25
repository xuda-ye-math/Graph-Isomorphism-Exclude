module

public import GIReduce.LogSquared.Positions.TreeDualDetectSelection

@[expose] public section

/-! # Descending to a simple factor from the entire active group -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
open Function Subgroup GI.RadicalFree GI.LogSquared.Models
open scoped _root_.Classical
variable {G H : Type} [Group G] [Group H] {b : ℕ}

open GI.Linear Module
variable {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    [Finite G] {p r : ℕ} (k : High G p r) (μ : k.E →* (V ≃ₗ[F] V))
    (w : Chosen μ (fun i => (cover k i).L.subtype) r) (i : k.I)

abbrev image := (onPart μ (w.W i)).range

theorem surjects : Surjective (w.project μ _ i) := by
  apply w.project_onto
  simpa using axes_generate k.central (cover k)

theorem link :
    ∃ f : image k μ w i →* k.T i, Surjective f ∧ f.ker ≤ center (image k μ w i) ∧
      ∀ x, f ((onPart μ (w.W i)).rangeRestrict x) = factor k i x := by
  have := w.nontrivial μ _ i
  obtain ⟨f,hf,hz,he⟩ := descend (cover k i) _ (surjects k μ w i) k.central
  let a := f.comp (onPart μ (w.W i)).rangeRestrict
  have h : ⊤ ≤ a.eqLocus (factor k i) := by
    rw [← axes_generate k.central (cover k)]
    apply iSup_le
    intro j x hx
    let y : (cover k j).L := ⟨x,hx⟩
    change f ((onPart μ (w.W i)).rangeRestrict x) = factor k i x
    by_cases e : i = j
    · subst j
      exact (he y).trans (agree k i y).symm
    have hn : (onPart μ (w.W i)).rangeRestrict x = 1 :=
      Subtype.ext (DFunLike.congr_fun (w.alone i j e) y)
    rw [hn,map_one]
    change 1 = k.projection x i
    rw [(cover k j).agrees y]
    exact (Pi.mulSingle_eq_of_ne e _).symm
  exact ⟨f,hf,hz,fun x => h (mem_top x)⟩

end GI.LogSquared.Positions.Mixed.Passive.DualAxis.Detect
end
