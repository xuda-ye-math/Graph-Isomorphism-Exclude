module

public import Isomorphism.First.Enumeration.Table.Computes
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.AttachRAM.Execute

@[expose] public section

/-!
# One source relation for every attachment

The witnesses select the abstract site and the suffix script. The
visible implementation reconstructs all needed data from the unmodified
packet, the degree and the work scale.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

namespace GI.Quartic.Large.Linear.Jobs.AttachRAM

open GI.RAM GI.RAM.Formula GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular
open GI.RAM.First GI.RAM.First.Image GI.RAM.ShortRead
open scoped IsMulCommutative GI.Faithful.Layer.Slice

open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Quartic.Large.Linear.Engine

variable {ρ : Tables.Rates} (T : ∀ d, 5 ≤ d → Tables.Reduction ρ d)

def Scene.Uses (x : Scene) : Prop :=
  x.q.t.rates = ρ ∧ HEq x.S.tables (T x.q.d x.hd)

def Supports (a : Source) : Prop :=
  ∃ (x : Scene) (l : Script), x.Uses T ∧ x.Accepted l x.projected ∧ a = x.sample l

theorem plays (W : Traversal) (good : TableRAM.EnumerationComputes T GI.Quartic.OrdinaryRAM.Timing.work) :
    Jobs.Visible.Plays (Supports T) := by
  intro α Γ a ha hd hw hp
  choose x l use accepted eq using ha
  have he : a = fun i => (x i).sample (l i) := funext eq
  subst a
  have h : Given Γ x := ⟨hd,hw,Join.Data.of_word hp⟩
  exact h.execute good (fun i => (use i).1) (fun i => (use i).2) W l accepted

theorem Scene.displays (x : Scene) (use : x.Uses T) :
    Jobs.Visible.Displays x.P x.f x.job x.step (Supports T) := by
  obtain ⟨l,h,ok⟩ := x.physical x.projected
  exact ⟨x.script l,x.trace l h,x,l,use,ok,rfl⟩

end GI.Quartic.Large.Linear.Jobs.AttachRAM
