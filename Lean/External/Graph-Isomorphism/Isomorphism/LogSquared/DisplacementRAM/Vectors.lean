module

public import Isomorphism.LogSquared.DisplacementRAM.Offset

@[expose] public section

/-! # The two vector columns computed from any correct lift -/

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

open GI.RAM.Quartic
namespace Data

variable {u : α → Source} (h : Data Γ u) (main : GI.CFSG)
include h

variable (hx : Affine.Data Γ (M := fun i => (u i).N) (fun i => (u i).act) (fun i => (u i).x))
include hx

variable (a : ∀ i, ((u i).orbit main).Index) (ha : Num Γ (fun i => (a i).val))
include ha

theorem vectors :
    Word Γ (fun i => Elimination.row (u i).N.coords.tests (((u i).rows main).source (a i))) ∧
    Word Γ (fun i => Elimination.row (u i).N.coords.tests (((u i).rows main).target (a i))) := by
  obtain ⟨t,ht,eq⟩ := h.offset main a ha
  obtain ⟨hm,hv⟩ := hx.evaluate (fun i => (u i).view.faithful) t ht
  have v : Word Γ (fun i => Elimination.row (u i).N.coords.tests ((u i).x.f (t i))) := hv
  have w := Operators.eval (fun i => (u i).N.coords) (fun i => (u i).N.coords.tests)
    (fun i => (u i).N.action.act (t i)) (fun i => (u i).x.target)
    hx.prime hx.width hx.width hx.basis hm hx.target
  refine ⟨v.congr (fun i => congrArg (Elimination.row (u i).N.coords.tests) (eq i).2),?_⟩
  apply (Elimination.sub_row hx.prime
    (Elimination.sub_row hx.prime w (Elimination.neg_row hx.prime v)) hx.target).congr
  intro i
  rw [sub_neg_eq_add,(eq i).1,(eq i).2]
  rfl

end Data

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.ShortPerfect.Marked
end
