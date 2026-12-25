module

public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Positive

@[expose] public section

/-!
# Executing both segments of an attachment

The first bit of the projected answer is the only test made here.
The reindexed context retains the original attachment packet for
the rest of the computation.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine

namespace Given

variable {α : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Given Γ x)

include h

variable {ρ : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction ρ d}
    (good : TableRAM.EnumerationComputes T GI.Quartic.OrdinaryRAM.Timing.work) (rate : ∀ i, (x i).q.t.rates = ρ)
    (actual : ∀ i, HEq (x i).S.tables (T (x i).q.d (x i).hd))

include good rate actual

variable (W : Traversal)

include W

theorem suffix (l : α → Script) (ok : ∀ i, (x i).Accepted (l i) (x i).projected)
    (hw : Word Γ (fun i => (x i).firstWord)) :
    Plays Γ l (fun i => (x i).output (x i).projected) := by
  have hb := emptyBit (z := fun i => (x i).projected)
    (fun i => reply (x i).q.Top.subtype) hw (fun _ => rfl) (fun _ _ => rfl)
  apply Plays.option hb
  · intro β e he
    apply (Plays.done (Word.bit _ false)).congr
    · intro i
      have hv := ok (e i)
      rw [he i] at hv
      exact (show l (e i) = [] from hv).symm
    intro i
    rw [he i]
    rfl
  intro β e c he
  have hc : Word (Γ.reindex e) (fun i => coset (x (e i)).q.Top.subtype (c i)) := by
    apply ((hw.reindex e).drop (Num.const _ 1)).congr
    intro i
    dsimp only [Function.comp_apply,Scene.firstWord]
    rw [he i]
    rfl
  exact (h.reindex e).positive good (fun i => rate (e i)) (fun i => actual (e i)) W
    (fun i => l (e i)) (fun i => ok (e i)) c he hc

theorem execute (l : α → Script) (ok : ∀ i, (x i).Accepted (l i) (x i).projected) :
    Plays Γ (fun i => ((x i).sample (l i)).log) (fun i => ((x i).sample (l i)).answer) := by
  change Plays Γ (fun i => (x i).firstLog ++ l i) _
  apply Plays.bind (h.first good rate actual) (r := l)
  intro β e hw
  exact ((h.reindex e).suffix good (fun i => rate (e i)) (fun i => actual (e i)) W
    (fun i => l (e i)) (fun i => ok (e i)) hw).congr
    (fun _ => rfl) (fun i => ((x (e i)).returned (l (e i))).symm)

end Given

end GI.Quartic.Large.Linear.Jobs.AttachRAM
