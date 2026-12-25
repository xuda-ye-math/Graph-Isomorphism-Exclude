module

public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Play

@[expose] public section

/-!
# Combining the two parts of the perfect branch

A complete first run supplies the restored matrix and the outer
answer in two framed fields. The continuation obtains no semantic
witnesses from the tape and may use only these fields and the
data of the original question.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Layers GI.RAM.Quartic.Aligned

namespace Source

variable (u : Source)

abbrev fullLog (f : u.service) := u.raisedLog ++ u.lastLog f

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T Timing.work)
    (rate : ∀ i, (u i).s.a.t.rates = r)
    (actual : ∀ i, HEq (u i).s.a.S.tables (T (u i).s.a.d (u i).s.a.hd))
    (hd : Num Γ (fun i => (u i).s.a.d))

include good rate actual hd

theorem play (hf : ∀ i, (u i).Valid) (f : ∀ i, (u i).service) :
    Plays Γ (fun i => (u i).fullLog (f i)) (fun i => (u i).lastWord (f i)) := by
  apply Plays.bind (r := fun i => (u i).lastLog (f i)) (h.play_raised hw good rate actual hd hf)
  intro β e hp
  obtain ⟨hM,hV⟩ := Common.Fields.split (w := fun i => (u (e i)).rowMatrix)
    (tail := fun i => (u (e i)).topAnswer) hp
  exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).play_second
    (hw.reindex e) hM hV (fun i => f (e i))

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
