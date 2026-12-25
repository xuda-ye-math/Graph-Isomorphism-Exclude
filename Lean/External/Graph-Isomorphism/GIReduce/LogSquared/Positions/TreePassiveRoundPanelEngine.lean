module

public import GIReduce.LogSquared.Positions.TreePassiveRoundChooseChange

@[expose] public section

/-!
# Assemble all recursive data from the single-panel procedures
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

namespace Passive
open GI.FiniteAlgebra GI.FiniteAlgebra.Transport Module FrameTree
variable {p ℓ : ℕ} [Fact p.Prime] {Y : Type} {z : Limits}
open GI.LogSquared.Models
variable (main : CFSG) (c : CoverFacts) (facts : PolarFacts)
    [Fintype Y] [DecidableEq Y] (v : Instance p Y z) (S : PanelState p ℓ v.P)

def panelPlans : ProductPlans (panelEncoding p ℓ) (pairRate 1) v := by
  intro _ w hw _ hs h U
  exact (panelChange w main c facts (hw.symm ▸ S) h U).step

abbrev PanelWork (p : ℕ) [Fact p.Prime] :=
  ∀ {Y : Type} [Fintype Y] [DecidableEq Y] {z : Limits} (v : Instance p Y z),
    0 < v.d → Σ D : Setup v, D.Routines v

variable (W : PanelWork p)

def panelEngine (ℓ : ℕ) : Engine (panelEncoding p ℓ) (pairRate 1) := by
  intro Y _ _ z w hp s
  let D := W w hp
  exact ⟨D.1,D.2,panelChildren w s D.1,panelPlans main c facts w s⟩

variable (hs : Group.IsSolvable (perm v.q.incl).toPerm.range)
    (U : Bases v) (ht : z.t = eighth z.r)

def panelSolve : v.Certificate :=
  screenedRun main (panelEngine main c facts W ℓ) v hs U (fun _ => S) S.window.positive ht

theorem panel_result :
    let x := panelSolve main c facts v S W hs U ht
    answers x.result.answer = mixedSet v.q.task.action v.q.C v.q.x v.q.y ∧
    BudgetTest.Short x.result.answer ∧
    (∀ h, x.result.answer = some h → v.q.task.move h.rep x.unit v.q.x = v.q.y) :=
  screened_result main (panelEngine main c facts W ℓ) v hs U (fun _ => S) S.window.positive ht

end Passive

end Mixed
end GI.LogSquared.Positions
end

