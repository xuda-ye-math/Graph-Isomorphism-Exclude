module

public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Dialogue

@[expose] public section

/-!
# Simultaneous chart dispatch

The two visible control bits decide which of the three verified
scripts to execute. No test for the proof of an empty clip is made.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Abelian.Preliminary GI.Service GI.RAM.ShortRead.Pullback
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine
open ChartRAM GI.Height

namespace Comparison

variable (y : Comparison)

def Certificate (l : Script) : Prop :=
  (∀ h : y.x.blank, y.x.BlankAnswer h l (y.answer y.program)) ∧
  (∀ hn : ¬ y.x.blank, y.x.C.selected ≠ true → y.x.DirectAnswer hn l (y.answer y.program)) ∧
  ∀ hn : ¬ y.x.blank, ∀ hs : y.x.C.selected = true,
    ∃ (he : y.x.C.EmptyClip) (s : (Selected.mk y hn hs he).Schedule), l = s.script

theorem realized (he : y.x.C.EmptyClip) :
    ∃ l : Script, y.observes y.program l ∧ y.Certificate l := by
  by_cases h : y.x.blank
  · obtain ⟨l,v,ans⟩ := y.blank_call h
    exact ⟨l,v,fun _ => ans,fun hn => (hn h).elim,fun hn => (hn h).elim⟩
  by_cases hs : y.x.C.selected = true
  · let u := Selected.mk y h hs he
    obtain ⟨s⟩ := u.scheduled
    exact ⟨s.script,s.visible,fun hb => (h hb).elim,
      fun _ hf => (hf hs).elim,fun _ _ => ⟨he,s,rfl⟩⟩
  obtain ⟨l,v,ans⟩ := y.direct_call h hs
  exact ⟨l,v,fun hb => (h hb).elim,fun _ _ => ans,fun _ ht => (hs ht).elim⟩

theorem plays {α : Type} {Γ : Formula.Context α} {y : α → Comparison}
    (h : Trial.Input Γ (fun i => (y i).x)) (W : Traversal)
    {r : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction r d}
    (good : TableRAM.EnumerationComputes T GI.Quartic.OrdinaryRAM.Timing.work) (rates : ∀ i, (y i).t.rates = r)
    (actual : ∀ i, HEq (y i).S.tables (T (y i).x.d (y i).x.hd))
    (l : α → Script) (ok : ∀ i, (y i).Certificate (l i)) :
    Plays Γ l (fun i => reply (y i).x.H.subtype ((y i).answer (y i).program)) := by
  apply Plays.ifTest h.blank
  · intro β e hb
    exact (h.reindex e).runBlank hb W (fun i => l (e i))
      (fun i => (y (e i)).answer (y (e i)).program) (fun i => (ok (e i)).1 (hb i))
  intro β e hn
  have h₁ := (h.reindex e).given hn
  apply Plays.ifTest h₁.selected
  · intro γ f hs
    choose h₀ s hl using fun i => (ok (e (f i))).2.2 (hn (f i)) (hs i)
    let u := fun i => Selected.mk (y (e (f i))) (hn (f i)) (hs i) (h₀ i)
    have hh : Selected.Running ((Γ.reindex e).reindex f) u T :=
      ⟨h₁.reindex f,W,good,fun i => rates (e (f i)),fun i => actual (e (f i))⟩
    exact (hh.run s).congr (fun i => (hl i).symm) (fun _ => rfl)
  intro γ f hs
  exact ((h.reindex e).reindex f).runDirect (fun i => hn (f i)) W (fun i => l (e (f i)))
    (fun i => (y (e (f i))).answer (y (e (f i))).program)
    (fun i => (ok (e (f i))).2.1 (hn (f i)) (hs i))

end Comparison

end GI.Quartic.Large.Linear.Jobs.AttachRAM
