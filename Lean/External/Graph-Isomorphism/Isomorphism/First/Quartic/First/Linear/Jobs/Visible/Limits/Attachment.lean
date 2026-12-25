module

public import GIReduce.Bound.Enumeration.Ordinary.Attachment
public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import Isomorphism.First.Quartic.First.Linear.Jobs.Visible.Limits.Vector
public import GIReduce.Vector.Homogeneous.Quartic.Attachment.Action

@[expose] public section

/-!
# All attachment replies, including closed gates

The correctness predicate for an attachment only entails a short list
when its gate holds. The concrete solver returns the empty list of
solutions when the gate fails. This second branch is needed to obtain
a bound for every auxiliary address.
-/

noncomputable section

variable {machineTime : ℕ → ℕ} [timing : GI.Quartic.OrdinaryRAM.Timing machineTime]

variable {cellPower : ℕ} [GI.Enumeration.Cells cellPower]

namespace GI.Quartic.Large.Linear.Jobs.Visible.Limits

open GI.RAM GI.RAM.Formula GI.Quartic.OrdinaryRAM
open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration GI.Tasks
open GI.Faithful.Ordinary.Elementary GI.Faithful.Ordinary.Elementary.LinearSolver
open scoped IsMulCommutative GI.Faithful.Layer.Slice

attribute [local instance] Task.typeDecidable Task.typeFintype

variable {d e k N : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    (a : Invocation U)

def UsesAttachments : Prop :=
  ∃ h : 126 ≤ t.a,
    a.I.attachment = GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.actions a.R U.S U.h h GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.copies_at_root

theorem reject (actual : UsesAttachments a) (y : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment a.R t e) (bad : ¬ y.gate) :
    ((a.P.execute (.inr (.inr (.inr y)))).run a.f) = (none : y.parent.frame.Raw) := by
  obtain ⟨large,eq⟩ := actual
  let z : a.X.Job := .inr (.inr y)
  let go := a.P.recall (.inr z)
  have expand : a.P.execute (.inr z) = (a.I.attachment y go).body :=
    a.P.unfold_execute (.inr z)
  change (a.P.execute (.inr z)).run a.f = _
  rw [expand,eq]
  unfold GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.actions GI.Faithful.Ordinary.Frame.Enumeration.FullAttachment.action
  rw [dite_eq_right bad]
  rfl

theorem attachment_short (hn : a.credit ≤ N) (actual : UsesAttachments a)
    (y : GI.Faithful.Ordinary.Frame.Quartic.FullAttachment a.R t e) : Short a (answerBound t e N) (.inr (.inr y)) := by
  let z : a.X.Job := .inr (.inr y)
  have small : ∀ x, (a.P.execute (.inr z)).run a.f = some x →
      x.generators.length ≤ Nat.card y.parent.points * Nat.card y.parent.points := by
    by_cases h : y.gate
    · have good : y.Good ((a.P.execute (.inr z)).run a.f) := a.correct (.inr z)
      exact (good h).2
    intro x hx
    exact absurd ((reject a actual y h).symm.trans hx) (by intro eq; cases eq)
  exact child_size (v := ChartRAM.chartPower t) (recursive y.parent)
    (recursive_fits a hn y.parent) _ small

end GI.Quartic.Large.Linear.Jobs.Visible.Limits

