module

public import Isomorphism.LogSquared.LocalRAM.SeedsInstalled
public import Isomorphism.First.Quartic.Ordinary.RowSource.Result

@[expose] public section

/-!
# Reading the original source before any shortening

The first pass and both later passes can use the ordinary source
reader. The selected slice follows from the reached-frame invariant.
-/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput

namespace Bilateral

open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open GI.Quartic.OrdinaryRAM.Regular.Rows
open GI.LogSquared.Feedback

open GI.Quartic.OrdinaryRAM
open GI.RAM.Quartic.Aligned.Common

variable {α : Type} {Γ : Formula.Context α} {x : α → Row}

abbrev Row.original (x : Row) (b : Bool) : Instance b :=
  ⟨x.u.d,x.u.hd,x.u.j,x.u.F,x.u.ht,x.w,x.u.m⟩

namespace Visible

variable (v : Visible Γ x)
include v

theorem reindex {β : Type} (f : β → α) : Visible (Γ.reindex f) (fun i => x (f i)) :=
  ⟨v.screen.reindex f,v.pair.reindex f⟩

theorem source (b : Bool) : Data Γ (fun i => (x i).original b) := by
  have hs := GI.Quartic.OrdinaryRAM.Regular.Layers.Visible.slice v.screen.data
    (fun i => (v.screen.valid i).1) (fun i => (v.screen.valid i).2) heightOperations b
  exact Data.readOfSlice (x := fun i => (x i).original b) v.screen.data.degree
    ((Fields.frame_word v.screen.data.source).append v.pair) hs

theorem short (p : Panel.Known Γ (fun i => (x i).small)) : Row.ShortBasis Γ x :=
  ⟨p,(v.source false).left,(v.source false).right⟩

theorem long (p : Panel.Known Γ (fun i => (x i).large)) : Row.LongBasis Γ x :=
  ⟨p,(v.source true).left,(v.source true).right⟩

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
