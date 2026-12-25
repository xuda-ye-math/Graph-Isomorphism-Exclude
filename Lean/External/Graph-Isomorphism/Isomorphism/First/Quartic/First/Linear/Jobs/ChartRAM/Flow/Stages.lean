module

public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Schedule

@[expose] public section

/-!
# Playing the stages against a single table service

The bounds and the rates select the same reduction at every site.
The measure stored in the chart supplies the external question prefix.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.ChartRAM

open GI.RAM GI.RAM.First GI.RAM.Formula GI.RAM.First.Image GI.Faithful
open GI.Abelian.Preliminary GI.Service GI.Abelian.Heavy.Compute.Central

open GI.RAM.ShortRead.Pullback GI.Quartic.OrdinaryRAM.Regular.Layers

open GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Tasks GI.Height GI.Quartic.Large.Linear.Engine
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Quartic.OrdinaryRAM

open GI.Quartic.OrdinaryRAM.Regular

structure Running {α : Type} (Γ : Context α) (y : α → Site)
    {r : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction r d) : Prop where
  given : Given Γ (fun i => (y i).x)
  traverse : Traversal
  table : TableRAM.EnumerationComputes T GI.Quartic.OrdinaryRAM.Timing.work
  rates : ∀ i, (y i).a.t.rates = r
  actual : ∀ i, HEq (y i).a.T (T (y i).x.d (y i).a.hd)

namespace Running

variable {α β : Type} {Γ : Context α} {y : α → Site} {r : Tables.Rates}
    {T : ∀ d, 5 ≤ d → Tables.Reduction r d} (h : Running Γ y T)
include h

theorem reindex (f : β → α) : Running (Γ.reindex f) (fun i => y (f i)) T :=
  ⟨h.given.reindex f,h.traverse,h.table,fun i => h.rates (f i),fun i => h.actual (f i)⟩

theorem header : Word Γ (fun i => (y i).a.header) := by
  apply ((Word.bit _ false).append h.given.data.measure.put).congr
  intro i
  rw [(y i).header,← (y i).size]
  rfl

variable (s : ∀ i, (y i).Schedule)

theorem ordinary (z : ∀ i, Test (y i).x.H)
    (left : Word Γ (fun i => coset (y i).x.H.subtype (z i).left))
    (right : Word Γ (fun i => coset (y i).x.H.subtype (z i).right)) :
    Plays Γ (fun i => (s i).events (.ordinary (z i)))
      (fun i => reply (y i).x.H.subtype ((y i).value (.ordinary (z i)))) :=
  h.given.ordinary (fun i => (y i).a.hd) (fun i => (y i).mask) z left right
    h.traverse _ _ (fun i => (s i).ordinary (z i))

variable (hs : ∀ i, (y i).x.C.selected = true)
include hs

theorem matching :
    Plays Γ (fun i => (s i).events (.matching (y i).first))
      (fun i => reply (y i).x.H.subtype ((y i).value (.matching (y i).first))) := by
  have h₁ := Matching.Stage.run (fun i => (y i).a) hs h.rates h.table h.actual h.given
    h.header (fun i => (y i).good)
  exact h₁.congr (fun i => ((s i).matching (hs i) (y i).first).symm)
    (fun i => ((y i).matching (hs i) (y i).first).2)

theorem centers (p : ∀ i, (y i).Pair)
    (hp : Word Γ (fun i => coset (Wreath.square (y i).x.H.subtype) (p i))) :
    Plays Γ (fun i => (s i).events (.centers (p i)))
      (fun i => reply (Wreath.square (y i).x.H.subtype) ((y i).value (.centers (p i)))) := by
  have ht : Twin.Input Γ (fun i => (y i).twin (hs i)) := ⟨h.given⟩
  exact ht.run (fun i => (y i).a.hd) (fun i => (y i).mask) p hp h.traverse _ _
    (fun i => (s i).centers (hs i) (p i))

end Running
end GI.Quartic.Large.Linear.Jobs.ChartRAM
