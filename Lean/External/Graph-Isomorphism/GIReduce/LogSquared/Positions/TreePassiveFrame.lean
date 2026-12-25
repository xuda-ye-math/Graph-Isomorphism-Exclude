module

public import GIReduce.LogSquared.Positions.TreePassivePortal

@[expose] public section

/-!
# Complete frame comparison and transfer to the recorded product iteration
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree Discrepancy

open GI.Service
variable {p : ℕ} [Fact p.Prime] {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits}

variable {E : Envelope Y} (main : CFSG) (S : Inputs p Y z E)
    (v : Instance p Y z) (h : E.Allows v) (s : 0 < v.d → S.State v)

open FrameTree.Levels

theorem frame_tree (ht : v.Tuned) :
    let x := frameRun main S v h s
    let y := x.log.value
    answers y.result.answer = mixedSet v.q.task.action v.q.C v.q.x v.q.y ∧
    BudgetTest.Short y.result.answer ∧
    (∀ c, y.result.answer = some c → v.q.task.move c.rep y.unit v.q.x = v.q.y) ∧
    (∀ e ∈ x.log.events, v.Below e.atNode ∧ e.OnBranch) ∧
    ∀ m : Meter, m.total x.log.events ≤
      2^(Plan.factor Test.familyCap * (v.area.sqrt+1)) * (m.factor z * v.weight m.base) := by
  intro x y
  exact ⟨y.result.sound,y.result.short,y.correct,fun e he =>
    ⟨x.visits e he,frameRun_branch main S v h s e he⟩,x.scaled v ht⟩

theorem record_frame (ht : v.Tuned) {k q a b : ℕ} (hq : v.area ≤ q) (N : Changes p Y z)
    (transfer : ∀ e ∈ (frameRun main S v h s).log.events,
      ((e.next (changes N)).map Bill.weight).sum ≤ 2^b * e.atNode.weight a)
    (contract : ∀ e ∈ (frameRun main S v h s).log.events, ∀ c ∈ e.children N, 2*c.mass ≤ q)
    (run : ∀ e ∈ (frameRun main S v h s).log.events, ∀ c ∈ e.children N, Recorded main b k c) :
    Recorded main b (k+1)
      ⟨q,v.weight a,(frameRun main S v h s).log.events.flatMap (Event.dims N)⟩ := by
  obtain ⟨T,t,he⟩ := frameRun_spec main S v h s
  exact Recorded.tree (S := T) h t _ he ht hq N transfer contract run

end Passive

end Mixed
end GI.LogSquared.Positions
end

