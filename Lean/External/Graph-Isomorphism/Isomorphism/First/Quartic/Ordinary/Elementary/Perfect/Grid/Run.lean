module

public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Matrix
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Grid.Entry

@[expose] public section

/-!
# Executing all entries of the actual orbit grid

The script includes each submitted short query in row-major order.
Validity of a cell's replies follows by inclusion in the full trace.
The computation does not inspect answers outside this trace.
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


theorem grid_cell (f : ∀ i, (u i).Answers)
    (M : Word Γ (fun i => (u i).gridWord (f i)))
    (a b : ∀ i, (u i).Orbit) (ha : Num Γ (fun i => (a i).val))
    (hb : Num Γ (fun i => (b i).val)) :
    Word Γ (fun i => Solvable.reply (Jobs.cover (u i).N)
      ((u i).entries (f i) (a i) (b i))) :=
  matrix_cell (fun i => Jobs.cover (u i).N) (fun i => (u i).entries (f i))
    h.seed.degree h.count M a b ha hb

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d)) (f : ∀ i, (u i).Answers)

include hw

variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T Timing.work)
    (rate : ∀ i, (u i).s.a.t.rates = r)
    (actual : ∀ i, HEq (u i).s.a.S.tables (T (u i).s.a.d (u i).s.a.hd))
    (hd : Num Γ (fun i => (u i).s.a.d))

include good rate actual hd

theorem play_grid (hf : ∀ i, (u i).clean (f i) (u i).grid) :
    Plays Γ (fun i => (u i).trace (f i) (u i).grid) (fun i => (u i).gridWord (f i)) := by
  let l := fun i a b => (u i).trace (f i) ((u i).entryQuery a b)
  let out := fun i a b => Solvable.reply (Jobs.cover (u i).N)
    (((u i).entryQuery a b).run (f i))
  have all : Batch.Pairs Γ (n := fun i => (u i).L.count) l out := by
    intro β Δ e r he a b ha hb
    exact (h.pull e r he).play_entry (hw.pull e r he) a b ha hb (fun i => f (e i))
      good (fun i => rate (e i)) (fun i => actual (e i)) (hd.pull e r he)
      (fun i => (u (e i)).entry_clean (f (e i)) (a i) (b i) (hf (e i)))
  exact (Plays.square h.count all).congr (fun i => (u i).grid_trace (f i))
    (fun i => (u i).grid_answer (f i))

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

