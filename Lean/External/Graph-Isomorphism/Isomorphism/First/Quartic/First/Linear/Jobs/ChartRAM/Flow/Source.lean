module

public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.ChartRAM.Flow.Run
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Dialogue

@[expose] public section

/-!
# One visible source relation for both physical chart ports

The chart, schedule and table identity witness the source assertion.
The formula consumes just the degree, its work scale and the input
packet. A single implementation of the table service works over all
sites of the family.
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

variable {r : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction r d)

namespace Site

def Uses (y : Site) : Prop :=
  y.a.t.rates = r ∧ HEq y.a.T (T y.x.d y.a.hd)

abbrev source (y : Site) (s : y.Schedule) : Source :=
  ⟨y.x.d,y.a.hd,y.x.X.word,y.response,s.script⟩

end Site

def Supports (a : Source) : Prop :=
  ∃ (y : Site) (s : y.Schedule), y.Uses T ∧ a = y.source s

theorem plays (W : Traversal) (table : TableRAM.EnumerationComputes T GI.Quartic.OrdinaryRAM.Timing.work) :
    GI.Quartic.Large.Linear.Jobs.Visible.Plays (Supports T) := by
  intro α Γ a ha hd hw hp
  choose y s ok eq using ha
  have he : a = fun i => (y i).source (s i) := funext eq
  subst a
  have data : Data Γ (fun i => (y i).x.X) :=
    (Data.read (tail := fun _ => []) (hp.congr (fun _ => (List.append_nil _).symm))).1
  have h : Running Γ y T :=
    ⟨⟨data,hd,hw⟩,W,table,fun i => (ok i).1,fun i => (ok i).2⟩
  exact h.run s

end GI.Quartic.Large.Linear.Jobs.ChartRAM
