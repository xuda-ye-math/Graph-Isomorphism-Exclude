module

public import Isomorphism.LogSquared.LocalRAM.MarkOrbits

@[expose] public section

/-!
# The regular-alphabet test at a visible position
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

open GI.Quartic.OrdinaryRAM.Regular
open GI.Tables

namespace Visible

variable (v : Visible Γ x)
include v

variable (main : GI.CFSG) (scale : Num Γ (fun i => (Scales.mk (x i).u.d).P))

include main scale

open GI.Height.Compute

theorem display (b : Bool) (a : ∀ i, (x i).u.F.Active b)
    (ha : Num Γ (fun i => ((x i).u.F.positionNumber b (a i)).val)) :
    RowMarks.Catalogue.Display Γ (fun i => RowMarks.catalogue (x i).u.F (a i).val) := by
  have hp := fun i => (v.screen.valid i).2
  have r := RowMarks.axes v.screen.data hp heightOperations b
  obtain ⟨hk,ht⟩ := r.indices a ha
  exact Symbols.display v.screen.data hp heightOperations main scale (fun i => (a i).val) hk ht

theorem regular (b : Bool) (a : ∀ i, (x i).u.F.Active b)
    (ha : Num Γ (fun i => ((x i).u.F.positionNumber b (a i)).val)) :
    Num Γ (fun i => bit (GI.Height.letters ((x i).u.F.Atom (a i).val) < 9)) := by
  apply (bit_isZero (v.display main scale b a ha).degree).congr
  intro i
  let c := RowMarks.catalogue (x i).u.F (a i).val
  let _ := c.simple
  let _ := c.finite
  let _ := c.perfect
  exact congrArg bit (propext (c.small_iff.trans (Detect.recognize_none c.v.D c.s c.hs)))

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
