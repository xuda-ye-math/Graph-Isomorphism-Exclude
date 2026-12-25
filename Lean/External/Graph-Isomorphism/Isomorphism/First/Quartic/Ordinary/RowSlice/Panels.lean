module

public import Isomorphism.First.Quartic.Ordinary.RowSlice.Half

@[expose] public section

/-!
# Assembling both panels for a side test

The left panel uses the common group. The right one is formed by
taking the preimage of its top in the grouped expansion. Both use
the cut window, with the ambient owner, the new point names, and the
row action restricted to the current top.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus
open GI.Height GI.Height.Alignment
open GI.Faithful.Linked.Presented.Common.Inside (filterRight)

namespace Half

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates} {b : α → Half r}
    (h : Rows.LateSide.Given Γ (fun i => (b i).side))
include h

variable (C : ∀ i, (b i).x.row.display.Common) (hi : ∀ i, (C i).Inside (b i).A)
    (hc : Rows.Panel.Known Γ (fun i => (b i).x.row.panel.common (C i)))
include hc

theorem panels : Panels Γ (fun i => (hi i).filterLeft (b i).D)
    (fun i => filterRight (C := C i) (b i).D)
    (fun i => (C i).host) (fun i => (b i).D.preimage_numbered (C i).Top (C i).numbered)
    (fun i => (C i).numbered) := by
  have v := preimage (fun i => (b i).D.panel) (fun i => (b i).D.joined.enlargement)
    (fun i => (b i).x.row.display.numbered) (fun i => (C i).Top)
    (fun i => (C i).numbered) (top (b := b) h) hc.numbered (action (b := b) h)
  have w := cuts (b := b) h
  have left := w.images (fun i => (C i).source) (fun i => (hi i).inclusion) hc.action
  exact ⟨hc.parameter,⟨hc.degree,hc.topDegree,hc.cover,hc.top⟩,v.1,
    ⟨hc.degree,hc.marks,hc.cover,left⟩,v.2,
    ⟨hc.topDegree,hc.rows,hc.numbered,hc.numberedRows⟩,w.incidence⟩

variable {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (ports : Ports Γ (fun i => (b i).x.port) T)
    (z : ∀ i, (b i).A.projection.hull)
    (hz : Scan.Table Γ (fun i => (b i).A.presented.permutation (z i)))
    {Y : α → Type} [∀ i, Group (Y i)] {t : α → ℕ}
    (B : ∀ i, Numbered (b i).x.port.d (t i) (Y i)) (y : ∀ i, Y i)
    (hy : Scan.Table Γ (fun i => (B i).action (y i)))
    (π : ∀ i, (C i).group →* Y i)
    (hp : Column Γ (fun i => (C i).host) (fun i => (B i).action.comp (π i)))
include ports hz hy hp

theorem trial :
    let test := fun i => (hi i).trial (b i).D (z i)
      ((b i).x.R.filter_displayed (b i).x.ord (b i).x.main (b i).x.estimates
        ((b i).x.s.contains (b i).x.w) (b i).A (b i).aligned (hi i)) (B i) (π i) (y i)
    Plays Γ (fun i => (b i).x.port.log ((b i).x.toSetup.solve (test i)))
      (fun i => QuarticJoined.reply (B i)
        ((b i).x.port.output ((b i).x.toSetup.solve (test i)))) :=
  firstBlock (fun i => (b i).x.toSetup) ports
    (fun i => (hi i).filterLeft (b i).D)
    (fun i => filterRight (C := C i) (b i).D)
    (fun i => (C i).host) (fun i => (b i).D.preimage_numbered (C i).Top (C i).numbered)
    (fun i => (C i).numbered)
    (fun i => (b i).x.R.filter_displayed (b i).x.ord (b i).x.main (b i).x.estimates
      ((b i).x.s.contains (b i).x.w) (b i).A (b i).aligned (hi i))
    (fun i => (b i).D.cuts.panel.action (z i))
    (fun i => (b i).D.panel.action (Presented.Common.Inside.classShift (b i).D (z i)))
    (panels (b := b) h C hi hc) (shift (b := b) h z hz) (Half.classShift (b := b) h z hz)
    B y hy π hp

end Half
end GI.Quartic.OrdinaryRAM.Regular.RowTrial

