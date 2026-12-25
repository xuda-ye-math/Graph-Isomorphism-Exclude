module

public import Isomorphism.LogSquared.LocalRAM.SweepHalves

@[expose] public section

/-! # Executing a restricted trial inside the common subgroup -/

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

open GI.Faithful.Linked.Presented.Common.Inside (filterRight)

namespace Half

variable {α : Type} {Γ : Formula.Context α} {r : ℕ} {b : α → Half r}
    (h : ReadSide Γ (fun i => (b i).side))
include h

variable (C : ∀ i, (b i).x.row.large.x.Common) (hi : ∀ i, (C i).Inside (b i).A)
    (hc : Rows.Panel.Known Γ (fun i => (b i).x.row.large.common (C i)))
include hc

variable (main : GI.CFSG) (tables : TablesPlay Γ (fun i => (b i).x.port))
    (ok : ∀ i q, Wide.valid q ((b i).x.port.f q))
    (z : ∀ i, (b i).A.projection.hull)
    (hz : Scan.Table Γ (fun i => (b i).A.presented.permutation (z i)))
    {Y : α → Type} [∀ i, Group (Y i)] {t : α → ℕ}
    (B : ∀ i, Numbered (b i).x.port.d (t i) (Y i)) (y : ∀ i, Y i)
    (hy : Scan.Table Γ (fun i => (B i).action (y i)))
    (π : ∀ i, (C i).group →* Y i)
    (hp : Column Γ (fun i => (C i).host) (fun i => (B i).action.comp (π i)))
include tables ok hz hy hp

theorem trial (size : ∀ i, Joined.Small (b i).x.y.F r ((hi i).trial (b i).D (z i)
      ((b i).x.R.filter_displayed ((b i).x.ord main) main.factors main.outer_estimates
        ((b i).x.s.contains (b i).x.w) (b i).A (b i).aligned (hi i)) (B i) (π i) (y i))) :
    let test := fun i => (hi i).trial (b i).D (z i)
      ((b i).x.R.filter_displayed ((b i).x.ord main) main.factors main.outer_estimates
        ((b i).x.s.contains (b i).x.w) (b i).A (b i).aligned (hi i)) (B i) (π i) (y i)
    Plays Γ (fun i => (b i).x.port.log ((b i).x.toDesk.solve main (test i) (size i)))
      (fun i => QuarticJoined.reply (B i)
        ((b i).x.port.output ((b i).x.toDesk.solve main (test i) (size i)))) :=
  firstBlock main (fun i => (b i).x.toDesk) tables ok
    (fun i => (hi i).filterLeft (b i).D)
    (fun i => filterRight (C := C i) (b i).D)
    (fun i => (C i).host) (fun i => (b i).D.preimage_numbered (C i).Top (C i).numbered)
    (fun i => (C i).numbered)
    (fun i => (b i).x.R.filter_displayed ((b i).x.ord main) main.factors main.outer_estimates
      ((b i).x.s.contains (b i).x.w) (b i).A (b i).aligned (hi i))
    (fun i => (b i).D.cuts.panel.action (z i))
    (fun i => (b i).D.panel.action (Presented.Common.Inside.classShift (b i).D (z i)))
    (panels (b := b) h C hi hc) (shift (b := b) h z hz) (Half.classShift (b := b) h z hz)
    B y hy π hp size

end Half

end GI.LogSquared.Wide.Wire.Sweep
end
