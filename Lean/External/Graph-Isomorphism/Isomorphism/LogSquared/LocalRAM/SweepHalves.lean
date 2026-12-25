module

public import Isomorphism.LogSquared.LocalRAM.SweepLabels

@[expose] public section

/-! # Columns, canonical lifts and incidence bits for the two side restrictions -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.Wide.Wire.Sweep

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open Bilateral
open GI.Quartic.OrdinaryRAM.Regular.Layers renaming Input → StageInput
open GI.RAM.Quartic.Aligned.Common
open GI.Faithful.Ordinary.Frame GI.Faithful.Ordinary.Frame.Mixed
open GI.Quartic.OrdinaryRAM.Regular
open GI.Height GI.Height.Alignment
open GI.RAM.ShortRead

namespace Half

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {b : α → Half r}
    (h : ReadSide Γ (fun i => (b i).side))
include h

theorem top : Column Γ (fun i => (b i).D.joined.enlargement)
    (fun i => (b i).x.row.large.x.numbered.action.comp (b i).D.panel.top) :=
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
    (fun i => (b i).x.row.large.x.numbered) (fun i => (b i).D.panel.top)
    (top (b := b) h) (fun i => (b i).A.projection.read (z i)) ht
  exact (action (b := b) h).element
    (fun i => Presented.Common.Inside.classShift (b i).D (z i)) hl

end Half

open GI.Faithful.Linked.Presented.Common.Inside (filterRight)

namespace Half

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {b : α → Half r}
    (h : ReadSide Γ (fun i => (b i).side))
include h

variable (C : ∀ i, (b i).x.row.large.x.Common) (hi : ∀ i, (C i).Inside (b i).A)
    (hc : Rows.Panel.Known Γ (fun i => (b i).x.row.large.common (C i)))
include hc

theorem panels : Panels Γ (fun i => (hi i).filterLeft (b i).D)
    (fun i => filterRight (C := C i) (b i).D)
    (fun i => (C i).host) (fun i => (b i).D.preimage_numbered (C i).Top (C i).numbered)
    (fun i => (C i).numbered) := by
  have v := RowTrial.preimage (fun i => (b i).D.panel) (fun i => (b i).D.joined.enlargement)
    (fun i => (b i).x.row.large.x.numbered) (fun i => (C i).Top)
    (fun i => (C i).numbered) (top (b := b) h) hc.numbered (action (b := b) h)
  have w := cuts (b := b) h
  have left := w.images (fun i => (C i).source) (fun i => (hi i).inclusion) hc.action
  exact ⟨hc.parameter,⟨hc.degree,hc.topDegree,hc.cover,hc.top⟩,v.1,
    ⟨hc.degree,hc.marks,hc.cover,left⟩,v.2,
    ⟨hc.topDegree,hc.rows,hc.numbered,hc.numberedRows⟩,w.incidence⟩

end Half

end GI.LogSquared.Wide.Wire.Sweep
end
