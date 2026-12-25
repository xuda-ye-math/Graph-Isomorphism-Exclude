module

public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.One

@[expose] public section

/-!
# Restoring an orbit entry

A successful lift may use the local answer only after the external
questions of this entry have been processed. The ambient generator
table, the inverse images and the transport are already visible.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Layers

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
    (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val))

include hw ha hb

variable (f : ∀ i, (u i).Answers)
variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T Timing.work)
    (rate : ∀ i, (u i).s.a.t.rates = r)
    (actual : ∀ i, HEq (u i).s.a.S.tables (T (u i).s.a.d (u i).s.a.hd))
    (hd : Num Γ (fun i => (u i).s.a.d))

include good rate actual hd

theorem play_entry
    (hf : ∀ i, (u i).clean (f i) ((u i).entryQuery (a i) (b i))) :
    Plays Γ (fun i => (u i).trace (f i) ((u i).entryQuery (a i) (b i)))
      (fun i => Solvable.reply (Jobs.cover (u i).N)
        (((u i).entryQuery (a i) (b i)).run (f i))) := by
  have ok : ∀ i, (u i).clean (f i) ((u i).one (a i) (b i)) := by
    intro i t ht
    apply hf i t
    rw [(u i).entry_requests]
    exact ht
  let reply := fun i => ((u i).one (a i) (b i)).run (f i)
  have run := h.play_one hw a b ha hb f good rate actual hd ok
  have back : Plays Γ (fun i => (u i).trace (f i) ((u i).one (a i) (b i)))
      (fun i => Solvable.reply (Jobs.cover (u i).N)
        ((u i).entry (a i) (b i) (reply i))) := by
    apply run.finish
    intro β e hr
    exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).entry (hw.reindex e)
      (fun i => a (e i)) (fun i => b (e i)) (ha.reindex e) (hb.reindex e)
      (fun i => reply (e i)) hr
  exact back.congr
    (fun i => congrArg (List.map ((u i).message (f i)))
      ((u i).entry_requests (a i) (b i) (f i)).symm)
    (fun i => congrArg (Solvable.reply (Jobs.cover (u i).N))
      ((u i).entry_run (a i) (b i) (f i)).symm)

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

