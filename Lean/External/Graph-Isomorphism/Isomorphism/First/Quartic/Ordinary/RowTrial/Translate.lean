module

public import Isomorphism.First.Quartic.Ordinary.RowTrial.Checked

@[expose] public section

/-!
# Translating and shortening a checked comparison answer

The public column gives the projection of every generator in the
order used by the paired input. Sifting along that column also recovers
the projected representative. Its right multiplier is supplied in the
target numbering, which is the numbering used for compression.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.RowTrial

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Linked GI.Faithful.Ordinary
open Layers

open GI.Faithful.Ordinary.Frame GI.Simple RowFocus

namespace Setup

variable {r : Tables.Rates} (x : Setup r)
    {G Q : Type} [Group G] [Group Q] {m s k n : ℕ}
    (D : Linked.Paired x.port.d m s k n G Q) (data : D.Displayed x.frame x.a)

def numbering : Numbered x.port.d m G where
  action := D.cover
  injective := D.faithful
  gens := D.generators
  generated := D.generated
  classBound := (D.display_options x.ord x.scope x.budget data).classBound

end Setup

variable {α : Type} {Γ : Formula.Context α} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} (x : α → Setup r)
    (ports : Ports Γ (fun i => (x i).port) T)
    {G Q : α → Type} [∀ i, Group (G i)] [∀ i, Group (Q i)]
    {m s k n : α → ℕ}
    (D : ∀ i, Linked.Paired (x i).port.d (m i) (s i) (k i) (n i) (G i) (Q i))
    (data : ∀ i, (D i).Displayed (x i).frame (x i).a)
    (u v : ∀ i, Perm (n i))
    (h : PairData Γ D) (hu : Scan.Table Γ u) (hv : Scan.Table Γ v)
include ports h hu hv

variable {Y : α → Type} [∀ i, Group (Y i)] {t : α → ℕ}
    (R : ∀ i, Numbered (x i).port.d (t i) (Y i))
    (π : ∀ i, G i →* Y i) (z : ∀ i, Y i)
    (ht : Num Γ t) (hz : Scan.Table Γ (fun i => (R i).action (z i)))
    (hπ : PermList Γ (fun i => (D i).generators.map ((R i).action.comp (π i))))
include ht hz hπ

theorem translated :
    let trial := fun i => Trial.call (D i) (data i) (u i) (v i) (R i)
      (fun w => w.map (translateAlong (π i) (z i)))
    Plays Γ (fun i => (x i).port.log ((x i).solve (trial i)))
      (fun i => QuarticJoined.reply (R i) ((x i).port.output ((x i).solve (trial i)))) := by
  let w := fun i => (x i).port.output ((x i).ask (D i) (data i) (u i) (v i))
  have col : Column Γ (fun i => (x i).numbering (D i) (data i))
      (fun i => (R i).action.comp (π i)) := ⟨h.degree,ht,h.cover,hπ⟩
  have run := checked x ports D data u v h hu hv
  have result := run.finish (v := fun i => QuarticJoined.reply (R i)
      (Tables.shrink (R i) ((w i).map (translateAlong (π i) (z i))))) (by
    intro β e hw
    have hc := (col.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).change
      (fun b => w (e b)) hw
    have shift := Solvable.shift (fun b => (R (e b)).action) (fun b => π (e b))
      (fun b => z (e b)) (fun b => w (e b)) (ht.reindex e) (hz.reindex e) hc
    exact Rows.Paired.shorten (fun b => R (e b))
      (fun b => (w (e b)).map (translateAlong (π (e b)) (z (e b)))) (ht.reindex e) shift)
  dsimp only
  apply result.congr
  · intro i
    simp only [Port.log,Setup.solve,Trial.solve,Setup.ask,Query.requests,Query.requests_bind,
      List.append_nil]
  intro i
  simp only [w,Port.output,Setup.solve,Trial.solve,Setup.ask,Query.run,Query.run_bind]

end GI.Quartic.OrdinaryRAM.Regular.RowTrial

