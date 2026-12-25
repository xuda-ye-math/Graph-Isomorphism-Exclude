module

public import Isomorphism.First.Quartic.Ordinary.RowTrial.Translate
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Panels.Blocks
public import GIReduce.Bound.Height.AlignedTables.Comparison

@[expose] public section

/-!
# Trials supported by two visible actions on a common window

In the first trial the output is the whole product. In the remaining
trials the projection factors through the first covering group. Both
cases retain the actual ordered generators of the paired reduction.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} (x : α → Setup r)
    (ports : Ports Γ (fun i => (x i).port) T)
    {G H Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] [∀ i, Group (Q i)]
    {m l s k n : α → ℕ}
    {D : ∀ i, Linked.Window (Q i) (k i) (n i)}
    (P : ∀ i, Linked.Panel (D i) (G i)) (R : ∀ i, Linked.Panel (D i) (H i))
    (M : ∀ i, Numbered (x i).port.d (m i) (G i))
    (N : ∀ i, Numbered (x i).port.d (l i) (H i))
    (U : ∀ i, Numbered (x i).port.d (s i) (Q i))
    (data : ∀ i, ((P i).paired (R i) (M i) (N i) (U i)).Displayed (x i).frame (x i).a)
    (u v : ∀ i, Perm (n i)) (h : Panels Γ P R M N U)
    (hu : Scan.Table Γ u) (hv : Scan.Table Γ v)
    {Y : α → Type} [∀ i, Group (Y i)] {t : α → ℕ}
    (B : ∀ i, Numbered (x i).port.d (t i) (Y i)) (z : ∀ i, Y i)
    (hz : Scan.Table Γ (fun i => (B i).action (z i)))
include ports h hu hv hz

theorem panels (π : ∀ i, (P i).Pairs (R i) →* Y i) (ht : Num Γ t)
    (hπ : PermList Γ (fun i => ((P i).numbering (R i) (M i) (N i) (U i)).gens.map
      ((B i).action.comp (π i)))) :
    let trial := fun i => (P i).trial (R i) (M i) (N i) (U i) (data i)
      (u i) (v i) (B i) (π i) (z i)
    Plays Γ (fun i => (x i).port.log ((x i).solve (trial i)))
      (fun i => QuarticJoined.reply (B i) ((x i).port.output ((x i).solve (trial i)))) :=
  translated x ports (fun i => (P i).paired (R i) (M i) (N i) (U i)) data
    (fun i => (u i)⁻¹) (fun i => (v i)⁻¹) h.data (hu.inv h.first.size) (hv.inv h.second.size)
    B π z ht hz hπ

theorem firstBlock (p : ∀ i, G i →* Y i)
    (hp : Column Γ M (fun i => (B i).action.comp (p i))) :
    let trial := fun i => (P i).trial (R i) (M i) (N i) (U i) (data i)
      (u i) (v i) (B i) ((p i).comp ((P i).left (R i))) (z i)
    Plays Γ (fun i => (x i).port.log ((x i).solve (trial i)))
      (fun i => QuarticJoined.reply (B i) ((x i).port.output ((x i).solve (trial i)))) :=
  panels x ports P R M N U data u v h hu hv B z hz
    (fun i => (p i).comp ((P i).left (R i))) hp.size
    (hp.after (fun i => ((P i).numbering (R i) (M i) (N i) (U i)).gens)
      (fun i => (P i).left (R i)) h.blocks.1)

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

