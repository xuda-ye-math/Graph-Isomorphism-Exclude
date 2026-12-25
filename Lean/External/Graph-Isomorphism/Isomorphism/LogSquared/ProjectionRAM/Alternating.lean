module

public import Isomorphism.LogSquared.ProjectionRAM.Shown

@[expose] public section

/-! # Read the recognized alternating letters above the cutoff -/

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
namespace Shown
open Formula First First.Image First.Affine.Chart GI.Tables.Label.Columns

open GI.RAM.QuarticProjection.Inflation.Chief (normalizer fixed dest)
open GI.RAM.QuarticProjection.Inflation.Chief.Recovered (decode)

variable (h : Shown Γ x) (g : ∀ i, (x i).t.J.cover.group)
    (hg : Scan.Table Γ (fun i => (x i).context.base.action (g i)))

include h hg

theorem value (hs : ∀ i, ¬ (x i).small)
    (u : ∀ i, Fin ((x i).degree (hs i))) (hu : Num Γ (fun i => (u i).val)) :
    Num Γ (fun i => (((x i).points (hs i)).act (u i) (g i)).val) := by
  let j := fun i => GI.Tables.Label.Columns.column (u i)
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

end Shown
end Selected

end GI.LogSquared.ProjectionRAM
end
