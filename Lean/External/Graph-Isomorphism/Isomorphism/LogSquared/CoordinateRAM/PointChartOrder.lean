module

public import Isomorphism.LogSquared.CoordinateRAM.PointChartRank

@[expose] public section

/-! # Local operations commute with the reindexing used by each natural cover -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.ModelPlay

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM.First.Quartic.Inflation.Affine.Mixed GI.RAM.First.Quartic.LabelScheme
open GI.LogSquared.Models GI.LogSquared.Classical.Twist.Data
open GI.LogSquared.Wide.Wire.CoordinatePlay.PointBoard
variable {u : α → Format} {m : α → ℕ} {d : α → Presentation}
    {r : ∀ i, RepresentationOf (u i) (m i) (d i)}

abbrev Operations := ℕ → ℕ → ℕ → ℕ → Question → Prop

theorem mappedRank {U V : Type} (l : List U) (g : U → V) (b : ℕ) (f : V → Prop) :
    atRank (l.map g) b f ↔ atRank l b (fun i => f (g i)) := by
  constructor
  · rintro ⟨i,h,p⟩
    refine ⟨i.cast (List.length_map _),h,?_⟩
    simp only [List.get_eq_getElem,List.getElem_map] at p
    exact p
  rintro ⟨i,h,p⟩
  refine ⟨i.cast (List.length_map _).symm,h,?_⟩
  simp only [List.get_eq_getElem,List.getElem_map]
  exact p

variable {F I : Type} [Field F] [Fintype I] {k : ℕ} (e : Fin k ≃ I)

theorem action_reindex (A : Matrix I I F) (x y z : Fin k → F) (q : Question) :
    actionTest A (x ∘ e.symm) (y ∘ e.symm) (z ∘ e.symm) q ↔
      actionTest ((Matrix.reindex e e).symm A) x y z q := by
  cases q with
  | act | dual =>
    simp only [actionTest]
    rw [← e.forall_congr_right]
    apply forall_congr'
    intro i
    rw [← Equiv.sum_comp e]
    simp only [Function.comp_apply,Equiv.symm_apply_apply]
    rfl
  | add =>
    rw [actionTest,actionTest,funext_iff,funext_iff,← e.forall_congr_right]
    simp only [Pi.add_apply,Function.comp_apply,Equiv.symm_apply_apply]
  | span =>
    apply exists_congr
    intro c
    rw [funext_iff,funext_iff,← e.forall_congr_right]
    simp only [Pi.smul_apply,Function.comp_apply,Equiv.symm_apply_apply]

theorem indexed_order [Fintype F] [DecidableEq F] [DecidableEq I] (s : CoverTable F)
    (e : Fin k ≃ I) {H : Type} (l : List H) (A : H → Matrix I I F) :
    indexed l A (vectorOrder s e).rows =
      indexed l (fun g => (Matrix.reindex e e).symm (A g)) (tuples s.rows k) := by
  funext b c h f q
  rw [vector_rows]
  unfold indexed
  simp only [mappedRank,action_reindex]

end GI.LogSquared.Wide.Wire.ModelPlay
end
