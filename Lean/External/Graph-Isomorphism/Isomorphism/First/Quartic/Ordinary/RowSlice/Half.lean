module

public import Isomorphism.First.Quartic.Ordinary.RowSlice.Preimage

@[expose] public section

/-!
# The two actions and shifts of a scheduled class

The first shift is the action of the packet's representative. The
second is the action of the canonical lift of its top to the grouped
cover. The choice of lift uses exactly the ordered enlarged list.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment

namespace Half

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {b : α → Half r}
    (h : Rows.LateSide.Given Γ (fun i => (b i).side))
include h

theorem top : Column Γ (fun i => (b i).D.joined.enlargement)
    (fun i => (b i).x.row.display.numbered.action.comp (b i).D.panel.top) :=
  (joined (b := b) h).expanded.1

theorem action : Column Γ (fun i => (b i).D.joined.enlargement)
    (fun i => (b i).D.panel.action) := by
  have ha := (joined (b := b) h).expanded.2
  exact ⟨ha.degree,ha.size,ha.source,(cuts (b := b) h).images
    (fun i => (b i).D.joined.complete) (fun i => (b i).D.includeHull) ha.image⟩

variable (z : ∀ i, (b i).A.projection.hull)
    (hz : Scan.Table Γ (fun i => (b i).A.presented.permutation (z i)))
include hz

theorem shift : Scan.Table Γ (fun i => (b i).D.cuts.panel.action (z i)) :=
  (cuts (b := b) h).action z (h.panel.expanded.2.element z hz)

theorem classShift :
    Scan.Table Γ (fun i => (b i).D.panel.action
      (Presented.Common.Inside.classShift (b i).D (z i))) := by
  have ht := h.panel.expanded.1.element z hz
  have hl := Column.liftOne (fun i => (b i).D.joined.enlargement)
    (fun i => (b i).x.row.display.numbered) (fun i => (b i).D.panel.top)
    (top (b := b) h) (fun i => (b i).A.projection.read (z i)) ht
  exact (action (b := b) h).element
    (fun i => Presented.Common.Inside.classShift (b i).D (z i)) hl

end Half
end GI.Quartic.OrdinaryRAM.Regular.RowTrial

