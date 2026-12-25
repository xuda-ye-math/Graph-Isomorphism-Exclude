module

public import Isomorphism.LogSquared.LocalRAM.SweepTranslate
public import Isomorphism.First.Quartic.Ordinary.RowTrial.Original

@[expose] public section

/-! # Projection of a displayed trial along either the pair or its first factor -/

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

variable {α : Type} {Γ : Formula.Context α} {e : ℕ} (main : GI.CFSG) (x : α → Desk e)
    (tables : TablesPlay Γ (fun i => (x i).port))
    (ok : ∀ i q, Wide.valid q ((x i).port.f q))
    {G H Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (H i)] [∀ i, Group (Q i)]
    {a m l s k n : α → ℕ}
    {D : ∀ i, Linked.Window (Q i) (k i) (n i)}
    (P : ∀ i, Linked.Panel (D i) (G i)) (R : ∀ i, Linked.Panel (D i) (H i))
    (M : ∀ i, Numbered (x i).port.d (m i) (G i))
    (N : ∀ i, Numbered (x i).port.d (l i) (H i))
    (U : ∀ i, Numbered (x i).port.d (s i) (Q i))
    (data : ∀ i, ((P i).paired (R i) (M i) (N i) (U i)).Displayed (x i).frame (a i))
    (u v : ∀ i, Perm (n i)) (h : Panels Γ P R M N U)
    (hu : Scan.Table Γ u) (hv : Scan.Table Γ v)
    {Y : α → Type} [∀ i, Group (Y i)] {t : α → ℕ}
    (B : ∀ i, Numbered (x i).port.d (t i) (Y i)) (z : ∀ i, Y i)
    (hz : Scan.Table Γ (fun i => (B i).action (z i)))
include tables ok h hu hv hz

theorem panels (π : ∀ i, (P i).Pairs (R i) →* Y i) (ht : Num Γ t)
    (hπ : PermList Γ (fun i => ((P i).numbering (R i) (M i) (N i) (U i)).gens.map
      ((B i).action.comp (π i))))
    (size : ∀ i, Joined.Small (x i).y.F e ((P i).trial (R i) (M i) (N i) (U i) (data i)
      (u i) (v i) (B i) (π i) (z i))) :
    let trial := fun i => (P i).trial (R i) (M i) (N i) (U i) (data i)
      (u i) (v i) (B i) (π i) (z i)
    Plays Γ (fun i => (x i).port.log ((x i).solve main (trial i) (size i)))
      (fun i => QuarticJoined.reply (B i) ((x i).port.output ((x i).solve main (trial i) (size i)))) :=
  translated main x tables ok (fun i => (P i).paired (R i) (M i) (N i) (U i)) data
    (fun i => (u i)⁻¹) (fun i => (v i)⁻¹) h.data (hu.inv h.first.size) (hv.inv h.second.size)
    B π z ht hz hπ size

theorem firstBlock (p : ∀ i, G i →* Y i)
    (hp : Column Γ M (fun i => (B i).action.comp (p i)))
    (size : ∀ i, Joined.Small (x i).y.F e ((P i).trial (R i) (M i) (N i) (U i) (data i)
      (u i) (v i) (B i) ((p i).comp ((P i).left (R i))) (z i))) :
    let trial := fun i => (P i).trial (R i) (M i) (N i) (U i) (data i)
      (u i) (v i) (B i) ((p i).comp ((P i).left (R i))) (z i)
    Plays Γ (fun i => (x i).port.log ((x i).solve main (trial i) (size i)))
      (fun i => QuarticJoined.reply (B i) ((x i).port.output ((x i).solve main (trial i) (size i)))) :=
  panels main x tables ok P R M N U data u v h hu hv B z hz
    (fun i => (p i).comp ((P i).left (R i))) hp.size
    (hp.after (fun i => ((P i).numbering (R i) (M i) (N i) (U i)).gens)
      (fun i => (P i).left (R i)) h.blocks.1) size

end GI.LogSquared.Wide.Wire.Sweep
end
