module

public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Schedule

@[expose] public section

/-!
# Executing the three kinds of service in a split dialogue

All service calls use the same degree and the same external table
reduction. The root measure in the attachment is retained when
the matching fragment posts its own questions.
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

namespace Selected

structure Running {α : Type} (Γ : Formula.Context α) (u : α → Selected)
    {r : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction r d) : Prop where
  given : ChartRAM.Given Γ (fun i => (u i).x)
  traverse : Traversal
  table : TableRAM.EnumerationComputes T GI.Quartic.OrdinaryRAM.Timing.work
  rates : ∀ i, (u i).y.t.rates = r
  actual : ∀ i, HEq (u i).y.S.tables (T (u i).x.d (u i).y.x.hd)

namespace Running

variable {α β : Type} {Γ : Formula.Context α} {u : α → Selected} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} (h : Running Γ u T)

include h

theorem reindex (f : β → α) : Running (Γ.reindex f) (fun i => u (f i)) T :=
  ⟨h.given.reindex f,h.traverse,h.table,fun i => h.rates (f i),fun i => h.actual (f i)⟩

theorem header : Word Γ (fun i => (u i).stage.header) := by
  apply ((Word.bit _ false).append h.given.data.measure.put).congr
  intro i
  change false :: Codec.nat.put (u i).y.x.measure = false :: Codec.nat.put (u i).y.j.measure
  rw [(u i).y.size]

theorem doubled : Pairing.Input Γ (fun i => (u i).double) := ⟨h.given⟩

variable (s : ∀ i, (u i).Schedule)

theorem matching :
    Plays Γ (fun i => (s i).events (.matching (u i).beginTest))
      (fun i => reply (u i).x.H.subtype ((u i).value (.matching (u i).beginTest))) := by
  have h₁ := General.Stage.run (fun i => (u i).stage) h.rates h.table h.actual h.given
    h.header (fun i => (u i).y.good)
  exact h₁.congr (fun i => ((s i).matching (u i).beginTest).symm)
    (fun i => ((u i).match_call (u i).beginTest).2)

theorem ordinary (p : ∀ i, (u i).double.TestPair)
    (left : Word Γ (fun i => coset (u i).double.square (p i).left))
    (right : Word Γ (fun i => coset (u i).double.square (p i).right)) :
    Plays Γ (fun i => (s i).events (.ordinary (p i)))
      (fun i => reply (u i).double.square ((u i).value (.ordinary (p i)))) :=
  h.doubled.run (fun i => (u i).y.x.hd) (fun i => (u i).y.x.masked) (fun i => (u i).empty)
    p left right h.traverse _ _ (fun i => (s i).ordinary (p i))

theorem centers (p : ∀ i, (u i).Pair)
    (hp : Word Γ (fun i => coset (u i).double.square (p i))) :
    Plays Γ (fun i => (s i).events (.centers (p i)))
      (fun i => reply (u i).double.square ((u i).value (.centers (p i)))) :=
  h.doubled.twin.run (fun i => (u i).y.x.hd) (fun i => (u i).y.x.masked)
    p hp h.traverse _ _ (fun i => (s i).centers (p i))

end Running

end Selected

end GI.Quartic.Large.Linear.Jobs.AttachRAM
