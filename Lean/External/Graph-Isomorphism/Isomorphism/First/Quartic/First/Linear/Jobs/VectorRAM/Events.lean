module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Port

@[expose] public section

/-!
# Ordered events below the search charge

The branch selected by the core search has its own local allowance.
Charging the search enlarges the allowance but makes no additional
call. This statement only mentions the physical input, returned word,
and the two exact projections of the event list.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.VectorRAM

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

variable (a : Invocation U) (z : a.X.Job) (c : Port z)

abbrev Event := Wire.Label (family a.R t e hd k) (a.R.Request t.rules) (.inr z)

def io (x : Event a z) :=
  ((Visible.visibleWire a.R t e hd k).ask (.inr z) x,(Visible.visibleWire a.R t e hd k).reply a.P a.f (.inr z) x)

def direct (q : a.R.Request t.rules) :=
  (false :: ShortRead.Second.question a.j.measure q.val,q.val.wireReply (a.f q))

abbrev Local (w b : ℕ) := Branch.Action (a.P.recall (.inr z)) w b

def Captures {w b : ℕ} (g : Local a z w b) (ok : Regular.Layers.Source → Prop) : Prop :=
  ∃ l : Regular.Layers.Script,
    (∃ xs : List (Event a z), l = xs.map (io a z) ∧
      xs.filterMap Sum.getLeft? = g.visits a.f ∧
      xs.flatMap (Wire.requests a.P a.f (.inr z)) = g.body.requests a.f) ∧
    ok ⟨d,hd,(packetAt z).word,(packetAt z).output (g.body.run a.f),l⟩

theorem charged {ok : Regular.Layers.Source → Prop}
    (cost : ℕ) (pay : cost ≤ localWork t.other a.j)
    (g : Local a z (localWork t.other a.j) (localCalls t.other a.j))
    (h : Captures a z g ok) :
    Visible.Displays a.P a.f z
      (GI.Faithful.Ordinary.Frame.Enumeration.charged hd U.h.paths (a.P.recall (.inr z)) cost pay g)
      ok := h

theorem only_short (l : List (a.R.Request t.rules)) :
    let xs : List (Event a z) := l.map Sum.inr
    l.map (direct a) = xs.map (io a z) ∧ xs.filterMap Sum.getLeft? = [] ∧
      xs.flatMap (Wire.requests a.P a.f (.inr z)) = l := by
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons q l ih =>
    exact ⟨congrArg (List.cons (direct a q)) ih.1,ih.2.1,congrArg (List.cons q) ih.2.2⟩

end GI.Quartic.Large.Linear.Jobs.VectorRAM
