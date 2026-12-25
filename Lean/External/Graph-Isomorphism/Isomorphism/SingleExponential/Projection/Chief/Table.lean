module

public import Isomorphism.SingleExponential.Projection.Chief.Known

@[expose] public section

/-!
# Permutation tables on the selected action

For large alternating groups each point consists of a component index
and a letter. The inverse permutation on the cover moves the component
and the lifted normalizer determines the new letter.
-/

namespace GI.RAM.QuarticProjection.SingleExponential.Chief.Known

open Formula First First.Image First.Affine.Chart GI.Tables.Label.Columns

open GI.RAM.QuarticProjection.Inflation.Chief (normalizer fixed dest)
open GI.RAM.QuarticProjection.Inflation.Chief.Recovered (decode)

variable {α : Type} {Γ : Context α} {x : α → Case}
    (h : Known Γ x) (g : ∀ i, (x i).t.J.cover.group)
    (hg : Scan.Table Γ (fun i => (x i).context.base.action (g i)))

include h hg

theorem value (hs : ∀ i, ¬ (x i).small)
    (u : ∀ i, Fin ((x i).degree (hs i))) (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => (((x i).points (hs i)).act (u i) (g i)).val) := by
  let j := fun i => column (u i)
  have r := ready x h.view h.degree hs
  obtain ⟨hj, hy⟩ := coordinates u r.count hu
  obtain ⟨hd, hr⟩ := h.view.route g hg j hj
  have hp := decode x hs (fun i => normalizer (x i).context (j i) (g i))
    hr (fun i => fixed (x i).context (j i) (g i)) r
  apply (tagged r.count (fun i => dest (x i).context (j i) (g i)) hd _
    (hp.apply (j := fun i => point (u i)) hy)).congr
  intro i
  exact congrArg Fin.val ((x i).action_point (hs i) (g i) (u i)).symm

theorem letters (hs : ∀ i, ¬ (x i).small) :
    Scan.Table Γ (fun i => ((x i).points (hs i)).toPerm (g i)) := by
  let n := fun i => (x i).degree (hs i)
  have hi : Scan.Table Γ (fun i => (x i).context.base.action ((g i)⁻¹)) := by
    apply Word.congr (hg.inv h.size)
    intro i
    simp only [map_inv]
  have hn : Num Γ n := (h.view.reps.count.congr (fun _ => List.length_map _)).mul
    (ready x h.view h.degree hs).count
  exact Scan.table hn ((h.liftFin n).value
    (fun j => (g j.1)⁻¹) (hi.liftFin n) (fun j => hs j.1) Sigma.snd (Num.finIndex Γ n))

theorem table : Scan.Table Γ (fun i => (x i).table (g i)) := by
  apply cases_word (P := fun i => (x i).small) h.test
  · let e := @Subtype.val α (fun i => (x i).small)
    apply Word.congr (((h.reindex e).numbered (fun z => z.property)).table (fun z => g (e z)) (Word.reindex hg e))
    intro z
    exact (x z.val).small_table z.property _
  · let e := @Subtype.val α (fun i => ¬ (x i).small)
    apply Word.congr ((h.reindex e).letters (fun z => g (e z)) (Word.reindex hg e)
      (fun z => z.property))
    intro z
    exact (x z.val).large_table z.property _

end GI.RAM.QuarticProjection.SingleExponential.Chief.Known
