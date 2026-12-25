module

public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Trace

@[expose] public section

/-!
# Executing the suffix on a nonempty projected coset

The projection theorem supplies the matching invariant required by
the synchronized-row formulas. The suffix ultimately returns the
pulled-back compressed word in the original vector frame.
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

namespace Scene

variable (x : Scene)

theorem fits (c : GeneratorCoset x.q.Top) (he : x.projected = some c) :
    x.q.MatchesCoset c := by
  have h := x.first_good
  rw [he] at h
  exact (show c.solutions = _ from h).le

theorem suffix_word (c : GeneratorCoset x.q.Top) (he : x.projected = some c) :
    x.output x.projected = vectorReply x.q.child.frame (x.q.reply x.gate c (x.answer c)) := by
  unfold output
  rw [he,x.successful]

end Scene

namespace Given

variable {α : Type} {Γ : Formula.Context α} {x : α → Scene} (h : Given Γ x)

include h

variable {ρ : Tables.Rates} {T : ∀ d, 5 ≤ d → Tables.Reduction ρ d}
    (good : TableRAM.EnumerationComputes T GI.Quartic.OrdinaryRAM.Timing.work) (rate : ∀ i, (x i).q.t.rates = ρ)
    (actual : ∀ i, HEq (x i).S.tables (T (x i).q.d (x i).hd))

include good rate actual

variable (W : Traversal)

include W

theorem positive (l : α → Script) (ok : ∀ i, (x i).Accepted (l i) (x i).projected)
    (c : ∀ i, GeneratorCoset (x i).q.Top) (eq : ∀ i, (x i).projected = some (c i))
    (hc : Word Γ (fun i => coset (x i).q.Top.subtype (c i))) :
    Plays Γ l (fun i => (x i).output (x i).projected) := by
  let u := fun i => (x i).comparison (c i)
  have accepted : ∀ i, (u i).Certificate (l i) := by
    intro i
    have hv := ok i
    rw [eq i] at hv
    exact hv
  have fit := fun i => (x i).fits (c i) (eq i)
  have inputs : Trial.Input Γ (fun i => (u i).x) :=
    ⟨h.degree,h.scale,h.data.chartData (fun i => (x i).gate) c fit hc⟩
  have run := Comparison.plays (y := u) inputs W good rate actual l accepted
  apply Plays.finish run
  intro β e recv
  have hh := h.reindex e
  apply (hh.data.reply (fun i => (x (e i)).gate) (fun i => c (e i))
    (fun i => fit (e i)) (hc.reindex e)
    (fun i => (x (e i)).answer (c (e i))) recv).congr
  exact fun i => ((x (e i)).suffix_word (c (e i)) (eq (e i))).symm

end Given

end GI.Quartic.Large.Linear.Jobs.AttachRAM
