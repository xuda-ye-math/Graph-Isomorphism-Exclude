module

public import Isomorphism.LogSquared.LocalRAM.Anchors

@[expose] public section

/-! # Testing the full-cover orbit of a marked letter -/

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

theorem markSystem (b : Bool) :
    Orbits.Known Γ (fun i => Thin.marks (x i).u.F b) := by
  apply v.cover (fun i => Marks.marks (x i).u.F b) (v.sizes main scale b).markCount
  intro β Δ e inc g hg
  have w := v.weaken inc
  apply Word.congr (Symbols.marks w.screen.data (fun i => (w.screen.valid i).2)
    heightOperations main (scale.weaken inc) g hg b)
  intro i
  simp only [Marks.marks,RightAction.toPerm_ofPerm]

theorem same (b : Bool) (p q : ∀ i, (x i).u.F.Mark b)
    (hp : Num Γ (fun i => ((x i).u.F.markNumber b (p i)).val))
    (hq : Num Γ (fun i => ((x i).u.F.markNumber b (q i)).val)) :
    Num Γ (fun i => bit (Marks.Same (x i).u.F b (p i) (q i))) :=
  ((v.markSystem main scale b).equal (fun i => (x i).u.F.markNumber b (p i))
    (fun i => (x i).u.F.markNumber b (q i)) hp hq).congr
    (fun i => congrArg bit (propext (Thin.same (x i).u.F b (p i) (q i)).symm))

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
