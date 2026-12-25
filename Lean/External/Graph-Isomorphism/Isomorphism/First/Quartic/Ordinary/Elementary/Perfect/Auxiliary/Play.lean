module

public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Perfect.Auxiliary.Second

@[expose] public section

/-!
# One optional preliminary call on the actual replay tape

The answer tape is not read until the nonempty branch emits the
normalized request. The inactive branch produces the empty coset
and does not advance the tape.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.Large.Linear GI.RAM.First.Quartic.Inflation
open GI.RAM.First GI.RAM.First.Image
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open Layers

private theorem present {α : Type} {Γ : Formula.Context α} {G : α → Type}
    [∀ i, Group (G i)] {m : α → ℕ} (u : ∀ i, G i →* Perm (m i))
    (t : ∀ i, Option (GeneratorCoset (G i))) (v : ∀ i, GeneratorCoset (G i))
    (hv : ∀ i, t i = some (v i)) (hm : Num Γ m)
    (ht : Word Γ (fun i => Solvable.reply (u i) (t i))) :
    Word Γ (fun i => ShortRead.Pullback.coset (u i) (v i)) := by
  apply Word.congr (ShortRead.Pullback.content u t hm ht)
  intro i
  rw [hv]
  rfl

namespace Source

variable (u : Source)

abbrev offered : Option u.ChartCoset := u.allowed

theorem lastLog_some (f : u.service) (v : u.ChartCoset) (hv : u.offered = some v) :
    u.lastLog f = [(u.chartAsk (u.normalized v),Jobs.response u.Cover.subtype (f (u.normalized v)))] := by
  rw [lastLog,u.second_some v hv]
  rfl

theorem lastWord_some (f : u.service) (v : u.ChartCoset) (hv : u.offered = some v) :
    u.lastWord f = Jobs.vectorReply u.N (u.recovered v (f (u.normalized v))) := by
  rw [lastWord,u.second_some v hv]
  rfl

theorem lastLog_none (f : u.service) (hv : u.offered = none) : u.lastLog f = [] := by
  rw [lastLog,u.second_none hv]
  rfl

theorem lastWord_none (f : u.service) (hv : u.offered = none) : u.lastWord f = [false] := by
  rw [lastWord,u.second_none hv]
  rfl

end Source

namespace Fields

variable {α : Type} {Γ : Formula.Context α} {u : α → Source} (h : Fields Γ u)

include h

variable (hw : Num Γ (fun i => Timing.work (u i).s.a.d))
include hw

variable (M : Word Γ (fun i => (u i).rowMatrix))
    (V : Word Γ (fun i => (u i).topAnswer))

include M V

theorem offered :
    Word Γ (fun i => Solvable.reply (u i).Cover.subtype (u i).offered) :=
  h.allowed hw M V

variable (f : ∀ i, (u i).service)

theorem play_present (v : ∀ i, (u i).ChartCoset)
    (hv : ∀ i, (u i).offered = some (v i)) :
    Plays Γ (fun i => (u i).lastLog (f i)) (fun i => (u i).lastWord (f i)) := by
  have hc := present (fun i => (u i).Cover.subtype) (fun i => (u i).offered)
    v hv (h.chartDegree hw) (h.offered hw M V)
  let r := fun i => (u i).normalized (v i)
  let c := fun i => f i (r i)
  have q : Word Γ (fun i => (u i).chartAsk (r i)) :=
    (Word.bit Γ true).append ((Word.bit Γ true).append
      ((Word.bit Γ true).append ((Word.bit Γ false).append (h.preliminary hw v hc))))
  have raw := Plays.ask q (fun i => Jobs.response (u i).Cover.subtype (c i))
  refine Plays.congr (Plays.finish raw (v := fun i => Jobs.vectorReply (u i).N
    ((u i).recovered (v i) (c i))) ?_) (fun i => ((u i).lastLog_some (f i) (v i) (hv i)).symm)
    (fun i => ((u i).lastWord_some (f i) (v i) (hv i)).symm)
  intro β e hr
  exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).recovered (hw.reindex e)
    (fun j => v (e j)) (hc.reindex e) (fun j => c (e j)) hr

theorem play_second :
    Plays Γ (fun i => (u i).lastLog (f i)) (fun i => (u i).lastWord (f i)) := by
  let z := fun i => (u i).offered
  have test := emptyBit (z := z) (fun i => Solvable.reply (u i).Cover.subtype)
    (h.offered hw M V) (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option test
  · intro β e hv
    exact (Plays.done (Word.bit (Γ.reindex e) false)).congr
      (fun i => ((u (e i)).lastLog_none (f (e i)) (hv i)).symm)
      (fun i => ((u (e i)).lastWord_none (f (e i)) (hv i)).symm)
  · intro β e v hv
    exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).play_present
      (hw.reindex e) (M.reindex e) (V.reindex e) (fun i => f (e i)) v hv

end Fields

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Perfect
