module

public import Isomorphism.LogSquared.PerfectRAM.Action

@[expose] public section

/-! # The short marker at the initial label of a projected equation -/

noncomputable section
set_option autoImplicit false
namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation.Affine.Mixed
open GI.LogSquared.Models

variable {α : Type} {Γ : Formula.Context α}

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.LogSquared.Wide.Wire GI.LogSquared.Feedback
open scoped IsMulCommutative GI.Faithful.Layer.Slice


open GI.LogSquared.Affine (Marker select)
open GI.RAM.First.Affine.Chart.Seed (stages)
open GI.Vector.Affine.Job (Seed)

structure Data (Γ : Formula.Context α) (u : α → Source) : Prop extends Fields Γ u where
  degree : Num Γ (fun i => (u i).d)
  scale : Num Γ (fun i => (Scales.mk (u i).d).P)

namespace Source
variable (u : Source) (main : GI.CFSG)

abbrev start := u.w.index (u.w.label 1)
abbrev tag := select u.w (u.w.label 1) main

theorem start_value :
    (u.marker u.start main).element.val = (u.tag main).element.val := by
  unfold marker start label tag
  rw [Equiv.symm_apply_apply]

end Source

namespace Data

variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h

theorem pull {β : Type} {Δ : Formula.Context β} (e : β → α) (r : Γ.Key → Δ.Key)
    (he : ∀ i z, Δ.val (r i) z = Γ.val i (e z)) :
    Data Δ (fun z => u (e z)) :=
  ⟨h.toFields.pull e r he,h.degree.pull e r he,h.scale.pull e r he⟩

theorem start : Num Γ (fun i => (u i).start.val) := by
  apply h.seed.index (fun _ => 1)
  apply Word.congr (Scan.Table.identity h.seed.degree)
  intro i
  simp only [map_one]

theorem selected :
    ∃ t : ∀ i, (u i).N.G, Scan.Table Γ (fun i => (u i).act (t i)) ∧
      ∀ i, (u i).w.q (t i) = ((u i).tag main).element.val := by
  obtain ⟨t,ht,eq⟩ := h.toFields.marker (fun i => (u i).start) h.start h.scale main h.degree
  exact ⟨fun i => (t i).val,ht,fun i =>
    (congrArg Subtype.val (eq i)).trans ((u i).start_value main)⟩

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
