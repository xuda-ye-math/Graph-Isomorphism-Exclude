module

public import Isomorphism.First.Enumeration.Table.Computes
public import GITheory.Bound.Enumeration.Scale
public import Isomorphism.First.Quartic.Ordinary.Elementary.Principal.Pending

@[expose] public section

/-!
# Chronological composition of the top table, probe and optional request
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

variable (s : Source)

abbrev tail (o : Option s.Grid) := lastMarked s.N s.gamma s.task.leaf.simple
  s.task.leaf.positive s.quotient s.chart s.presentation o

def afterTop (w : s.Grid) (t : s.TopAnswer) : Query s.MarkReply s.Answer :=
  .ask s.probeMark (fun b => s.pending w t b)

def afterGrid (w : s.Grid) (I : s.Table) : Query s.MarkReply s.Answer :=
  .ask (s.topMark I) (fun t => s.afterTop w t)

theorem tail_many (w : s.Grid) (hv : s.Valid w) (hm : 2 ≤ s.roster.length) :
    s.tail (some w) = s.afterGrid w (s.table w hv) := by
  rw [tail,lastMarked]
  have he := s.checked_eq w hv
  unfold checked at he
  erw [ite_eq_left hm,he]
  rfl

theorem tail_small (w : s.Grid) (hm : ¬ 2 ≤ s.roster.length) :
    s.tail (some w) = .done (w s.base s.base) := by
  rw [tail,lastMarked]
  erw [ite_eq_right hm]
  rfl

end Source

namespace Cells

variable {α : Type} {Γ : Formula.Context α} {u : α → Source}
    {w : ∀ i, (u i).Grid} (h : Cells Γ u w)

include h


variable (a : ∀ i, Delivery (u i)) (hs : ∀ i, (u i).Short (w i))

include hs in
theorem playAfterTop (t : ∀ i, (u i).TopAnswer)
    (ht : Word Γ (fun i => Jobs.response (u i).readout (t i)))
    (hc : ∀ i, GI.Tables.Compact (u i).x.F.degree (t i)) :
    Plays Γ (fun i => (a i).trace ((u i).afterTop (w i) (t i)))
      (fun i => (a i).output ((u i).afterTop (w i) (t i))) := by
  apply Plays.bind (h.fields.playProbe a)
    (r := fun i => (a i).trace ((u i).pending (w i) (t i) (a i).sample))
  intro β e hb
  exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).playPending
    (fun j => a (e j)) (fun j => hs (e j)) (fun j => t (e j)) (ht.reindex e)
    (fun j => hc (e j)) (fun j => (a (e j)).sample) hb

theorem playSmall (hm : ∀ i, ¬ 2 ≤ (u i).roster.length) :
    Plays Γ (fun i => (a i).trace ((u i).tail (some (w i))))
      (fun i => (a i).output ((u i).tail (some (w i)))) := by
  let k := fun i => (u i).base
  have hk := h.fields.index k h.fields.anchor
  have hw := h.fields.shorten (fun i => w i (k i) (k i)) (h.entry k k hk hk)
  apply (Plays.done hw).congr
  · intro i
    rw [(u i).tail_small (w i) (hm i)]
    rfl
  · intro i
    rw [(u i).tail_small (w i) (hm i)]
    rfl

variable {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T Timing.work)
    (rate : ∀ i, (u i).a.t.rates = r)
    (actual : ∀ i, HEq (u i).a.S.tables (T (u i).a.d (u i).a.hd))
    (hd : Num Γ (fun i => (u i).a.d)) (hw : Num Γ (fun i => Timing.work (u i).a.d))
    (hf : ∀ i, (u i).ShortValid)

include good rate actual hd hw hf

include hs

theorem playMany (hv : ∀ i, (u i).Valid (w i)) (hm : ∀ i, 2 ≤ (u i).roster.length) :
    Plays Γ (fun i => (a i).trace ((u i).tail (some (w i))))
      (fun i => (a i).output ((u i).tail (some (w i)))) := by
  let I := fun i => (u i).table (w i) (hv i)
  have play : Plays Γ (fun i => (a i).path ((u i).topMark (I i)))
      (fun i => Jobs.response (u i).readout ((a i).top (I i))) :=
    (h.playTop good rate actual hd hw hf hv hs).congr (fun i => ((a i).table (I i)).1.symm)
      (fun i => congrArg (Jobs.response (u i).readout) ((a i).table (I i)).2.symm)
  let q := fun i => (u i).afterTop (w i) ((a i).top (I i))
  have run : Plays Γ (fun i => (a i).trace ((u i).afterGrid (w i) (I i)))
      (fun i => (a i).output ((u i).afterGrid (w i) (I i))) := by
    apply Plays.bind play (r := fun i => (a i).trace (q i))
    intro β e ht
    exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).playAfterTop
      (fun j => a (e j)) (fun j => hs (e j)) (fun j => (a (e j)).top (I (e j))) ht
      (fun j => (a (e j)).short (I (e j)))
  apply run.congr
  · intro i
    rw [(u i).tail_many (w i) (hv i) (hm i)]
  · intro i
    rw [(u i).tail_many (w i) (hv i) (hm i)]

theorem playTail (hv : ∀ i, (u i).Valid (w i)) :
    Plays Γ (fun i => (a i).trace ((u i).tail (some (w i))))
      (fun i => (a i).output ((u i).tail (some (w i)))) := by
  have test : Num Γ (fun i => bit (2 ≤ (u i).roster.length)) := by
    apply ((Num.const Γ 2).iteLe h.fields.count (Num.const Γ 1) (Num.const Γ 0)).congr
    intro i
    split
    · exact (bit_true ‹_›).symm
    · exact (bit_false ‹_›).symm
  apply Plays.ifTest test
  · intro β e hm
    exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).playMany
      (fun j => a (e j)) (fun j => hs (e j)) good (fun j => rate (e j))
      (fun j => actual (e j)) (hd.reindex e) (hw.reindex e) (fun j => hf (e j))
      (fun j => hv (e j)) hm
  · intro β e hm
    exact (h.pull (Δ := Γ.reindex e) e id (fun _ _ => rfl)).playSmall (fun j => a (e j)) hm

end Cells

end GI.Quartic.OrdinaryRAM.Regular.ElementaryControl.Principal
