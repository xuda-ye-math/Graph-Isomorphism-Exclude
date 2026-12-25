module

public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Table
public import Isomorphism.First.Quartic.Ordinary.Layers.Options

@[expose] public section

/-!
# Running the projected table using its own numbered generators
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Faithful.Ordinary.Elementary GI.RAM.First GI.RAM.First.Image
open GI.Vector.Affine.Frame.Types GI.Abelian.Types

attribute [local instance] Task.typeDecidable Task.typeFintype


open Layers

namespace Source

variable (s : Source) (w : s.Grid) (hv : s.Valid w)

abbrev Short (w : s.Grid) := GridShort s.N s.gamma w

theorem top_fits (hs : s.Short w) : s.TopFits (s.table w hv) :=
  s.task.permit_table s.x.F s.x.exact (s.table w hv) <|
    checked_short s.N s.gamma s.task.leaf.simple s.task.leaf.positive s.quotient s.presentation
      w hs _ (s.checked_eq w hv)

end Source

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h


variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T Timing.work)
    (rate : ∀ i, (u i).a.t.rates = r)
    (actual : ∀ i, HEq (u i).a.S.tables (T (u i).a.d (u i).a.hd))
    (hd : Num Γ (fun i => (u i).a.d)) (hw : Num Γ (fun i => Timing.work (u i).a.d))
    (hf : ∀ i, (u i).ShortValid)

include good rate actual hd hw hf

theorem playTop (hv : ∀ i, (u i).Valid (w i)) (hs : ∀ i, (u i).Short (w i)) :
    Plays Γ (fun i => (u i).topLog ((u i).table (w i) (hv i)))
      (fun i => Jobs.response (u i).readout ((u i).topResult ((u i).table (w i) (hv i)))) := by
  let I := fun i => (u i).table (w i) (hv i)
  have hp := fun i => (u i).top_fits (w i) (hv i) (hs i)
  choose f valid log answer using fun i => (u i).top_simulation (I i) (hp i) (hf i)
  let x := fun i => (u i).tableCall (I i) (hp i) (f i)
  have header : Word Γ (fun i => (x i).header) :=
    (Word.bit Γ false).append h.fields.measure.put
  have packet : Word Γ (fun i => (x i).session.input) := by
    dsimp only [x,I,Source.tableCall,TableRAM.Call.session,TableRAM.Session.input]
    exact h.checkedPacket hv
  have run := good.direct x (fun i => (u i).a.hd) rate actual hd hw packet
    valid header (fun _ => rfl)
  exact run.congr log answer

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
