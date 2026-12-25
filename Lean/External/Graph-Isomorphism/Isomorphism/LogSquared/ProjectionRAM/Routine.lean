module

public import Isomorphism.LogSquared.ProjectionRAM.Reduce
public import Isomorphism.SingleExponential.Projection.Affine.Site
public import Isomorphism.First.Quartic.Ordinary.Affine.Step
public import GIReduce.Bound.LogSquared.Chief.Affine

@[expose] public section

/-! # Typed affine programs carrying explicit short-window exchanges -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.ProjectionRAM
open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.Quartic.Large.Linear GI.LogSquared.CoreRAM
variable {α : Type} {Γ : Formula.Context α} {d n : α → ℕ}
    {t : ∀ i, TopQuestion (d i)}

open GI.LogSquared.Feedback GI.LogSquared.Wide
open GI.Faithful.Ordinary GI.RAM.First.Labels
open GI.RAM.ShortRead.Second (project answer)
variable {k j w : ℕ}

open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Faithful.Layer
open GI.RAM.QuarticProjection
variable {q : α → One j}
open GI.Faithful.Inflated
open GI.RAM.First.Quartic.LabelStack (frames)
open GI.RAM.QuarticProjection.Inflation (row plan slice)
variable {x : One j}
open GI.RAM.Quartic.Aligned.Common
open GI.RAM.ShortRead
open GI.RAM.First.Quartic.Inflation.Affine.Descent (Problem)
open GI.RAM.First.Quartic.Inflation.Solvable (reply)
open GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine (Call Valid)
open scoped IsMulCommutative GI.Faithful.Layer.Slice
namespace ModuleStep
attribute [local instance] Call.v
variable {K : GI.LogSquared.Cyclic.Block}

structure Budget (K : GI.LogSquared.Cyclic.Block) (l a b d N : ℕ) (log : Script) : Prop where
  count : log.length ≤ LogSquaredBudget a b N d
  events : ∀ z ∈ log, ∃ v : WindowCall.Request,
    v.width ≤ GI.LogSquared.Listed.limit d N l ∧ v.event K = z

structure Answer (y : Problem j) where
  value : y.x.Reply
  log : Script

def Answer.output {y : Problem j} (z : Answer y) := reply y.u z.value.answer

structure Inputs (Γ : Formula.Context α) (r : α → Problem j) : Prop where
  degree : Num Γ (fun i => (r i).d)
  scale : Num Γ (fun i => (Scales.mk (r i).d).P)
  payload : Word Γ (fun i => (r i).input)

structure Routine (K : GI.LogSquared.Cyclic.Block) (j : ℕ) where
  l : ℕ
  a : ℕ
  b : ℕ
  run : ∀ y : Problem j, Chief.FromCover y.M y.N → Answer y
  play : ∀ {β : Type} {Δ : Formula.Context β} (y : β → Problem j)
    (o : ∀ i, Chief.FromCover (y i).M (y i).N), Inputs Δ y →
    Plays Δ (fun i => (run (y i) (o i)).log) (fun i => (run (y i) (o i)).output)
  priced : ∀ (y : Problem j) (hy : Chief.FromCover y.M y.N),
    Budget K l a b y.d y.N (run y hy).log

theorem origin (z : Valid j) : Chief.FromCover z.M z.N := by
  have hd := z.t.degree_le.trans z.h.1
  let _ := ChiefStep.section_normal (B := z.B.group) (U := z.U.group)
  exact ⟨z.t.J.degree,by omega,z.t.J.cover.group,⟨Chief.origin z.B.cover.project
    z.B.cover.project_surjective (z.B.factor z.U) z.e.left (z.B.characteristic z.U)⟩⟩

end ModuleStep

end GI.LogSquared.ProjectionRAM
end
