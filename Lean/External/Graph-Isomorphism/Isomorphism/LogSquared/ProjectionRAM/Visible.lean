module

public import Isomorphism.LogSquared.ProjectionRAM.Best

@[expose] public section

/-! # Compute the selected degree and every permutation on that domain -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.Faithful.Layer GI.Simple GI.Tables.Fixed
open GI.Enumeration.Inflation (orderPower)
open GI.RAM.QuarticProjection.SingleExponential.Chief (SectionData ready Case)
open GI.RAM.QuarticProjection.Inflation.Chief (View)
open GI.RAM.First.Affine.Chart
namespace Selected
variable {x : α → Case}
open GI.Tables.Label.Columns
namespace Shown
variable (h : Shown Γ x)
include h

theorem count (main : GI.CFSG) : Num Γ (fun i => (action main (x i)).n) := by
  unfold Formula.Num
  apply cases_word (P := fun i => (x i).small) h.test
  · let e := @Subtype.val α (fun i => (x i).small)
    have k := h.reindex e
    have z := k.orbit (fun y => y.property)
      (fun y => (Tags.pick (x (e y)).w (x (e y)).seed main).val)
      (k.index (fun y => y.property) main)
    apply Num.congr (z.count (fun y => (x (e y)).B.cover.generators_project))
    intro y
    dsimp only
    rw [action,dite_eq_left y.property]
    rfl
  · let e := @Subtype.val α (fun i => ¬ (x i).small)
    have k := h.reindex e
    have r := ready _ k.view k.degree (fun z => z.property)
    have hn := (k.view.reps.count.congr (fun _ => List.length_map _)).mul r.count
    apply Num.congr hn
    intro z
    dsimp only
    rw [action,dite_eq_right z.property,(x z.val).large_action z.property]
    rfl

theorem table (main : GI.CFSG) (g : ∀ i, (x i).t.J.cover.group)
    (hg : Scan.Table Γ (fun i => (x i).context.base.action (g i))) :
    Scan.Table Γ (fun i => (action main (x i)).act ((x i).B.cover.project (g i))) := by
  apply cases_word (P := fun i => (x i).small) h.test
  · let e := @Subtype.val α (fun i => (x i).small)
    apply Word.congr ((h.reindex e).induced (fun z => z.property) main
      (fun z => g (e z)) (Word.reindex hg e))
    intro z
    dsimp only
    rw [action,dite_eq_left z.property]
  · let e := @Subtype.val α (fun i => ¬ (x i).small)
    apply Word.congr ((h.reindex e).letters (fun z => g (e z)) (Word.reindex hg e)
      (fun z => z.property))
    intro z
    dsimp only
    rw [action,dite_eq_right z.property]
    exact (x z.val).large_table z.property _

end Shown
end Selected

end GI.LogSquared.ProjectionRAM
end
