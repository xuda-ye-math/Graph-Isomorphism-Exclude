module

public import Isomorphism.LogSquared.DisplacementRAM.Pick

@[expose] public section

/-! # Preserving rejection and imposing the prescribed row image -/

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

namespace Data


variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h


variable (a : ∀ i, ((u i).orbit main).Index) (ha : Num Γ (fun i => (a i).val))
include ha


variable (b : ∀ i, ((u i).orbit main).Index) (hb : Num Γ (fun i => (b i).val))
include hb

variable (r : ∀ i, (u i).N.Raw) (hr : Word Γ (fun i => Solvable.reply (u i).act (r i)))
include hr

open GI.LogSquared.Wide

theorem align :
    Word Γ (fun i => Solvable.reply (u i).act
      ((r i).bind (Equations.select ((u i).rows main).action (a i) (b i)))) := by
  let P := fun i => r i = none
  apply cases_word (P := P) (Solvable.absent (fun i => (u i).act) r hr)
  · apply (Word.bit _ false).congr
    intro z
    rw [show r z.val = none from z.property]
    rfl
  let e := @Subtype.val α (fun i => ¬P i)
  choose c hc using fun z : {i // ¬P i} =>
    Option.ne_none_iff_exists'.mp (show r (e z) ≠ none from z.property)
  have ht := h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)
  have hw := ht.pick main (fun z => a (e z)) (ha.reindex e)
    (fun z => b (e z)) (hb.reindex e) c
    ((hr.reindex e).congr fun z => congrArg (Solvable.reply (u (e z)).act) (hc z))
  apply hw.congr
  intro z
  rw [hc z]
  rfl

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
