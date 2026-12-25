module

public import Isomorphism.LogSquared.LocalRAM.Shifts
public import GIReduce.Bound.LogSquared.Wide.RowWidth
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Regions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Diagonal.Moving

@[expose] public section

/-! # The unexpanded paired instance for the initial comparison -/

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
open GI.RAM.Quartic.Focus

namespace Visible

variable (v : Visible Γ x)
include v

variable (main : GI.CFSG) (scale : Num Γ (fun i => (Scales.mk (x i).u.d).P))

include main scale

theorem twin :
    PairData Γ (fun i => Wide.Rows.diagonal (x i).lo (x i).w) := by
  have h := (v.bases main scale).1
  exact Panel.Known.diagonal (p := fun i => (x i).small)
    (fun i => (x i).left) (fun i => (x i).right)
    h.left h.right h.panel

theorem unchanged :
    Scan.Table Γ (fun i => (1 : Perm (Marks.count (x i).u.F false))) :=
  Scan.Table.identity (v.directory main scale).length

end Visible

end Bilateral
end GI.LogSquared.Wide.Wire
end
