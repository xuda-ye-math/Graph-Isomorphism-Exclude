module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Stages

@[expose] public section

/-!
# Running all immediate outcomes before either continuation

Both branches below are selected by reading bits of the computed
summary. The witnesses chosen in the proofs describe that summary.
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

variable {d e k : ℕ} {hd : 5 ≤ d} {t : Raised.Plan} {U : Installation t e hd k}
    {j : Internal d} {R : Frame j}

open GI.Vector.Homogeneous (Relative)

namespace Endgame

open GI.RAM.First GI.RAM.First.Image
open GI.Quartic.Model.Reduced.Installed
open GI.Faithful.Ordinary.Frame.Enumeration.Model (plan width budgetGrants)
open GI.Quartic.Model.Installed (localPlan)
open GI.Vector.Homogeneous GI.Vector.Homogeneous.Terminal

variable {main : GI.CFSG.Factors} {α β : Type} {Γ : Context α}

open GI.Bound GI.Tables
variable {T : Schedule}

open GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic
open GI.Vector.Homogeneous.Relative
open GI.Position.Batches
open GI.FiniteAlgebra

open GI.Quartic.OrdinaryRAM.Regular

namespace Screen

variable {A : Settings T} {y : α → Case A}

namespace Given

variable (h : Given Γ y) (size : Num Γ (fun i => (y i).x.size))

include h size

theorem further (linear : LinearStage A) (seed : SeedStage A)
    (s : ∀ i, (y i).b.x.Shape) (w : ∀ i, PLift (y i).Wide)
    (sel : ∀ i, (y i).outcome = .inr (s i,w i))
    (word : Word Γ (fun i => (y i).shapeWord (s i))) :
    Layers.Plays Γ (fun i => (y i).log) (fun i => (y i).answer) := by
  apply Layers.Plays.ifTest (Tape.leading word)
  · intro β f tag
    have part (i : β) : ∃ (z : (y (f i)).b.x.Seed)
        (hn : ¬ GI.Vector.Affine.Principal (y (f i)).b.M.action (y (f i)).b.x.f),
        s (f i) = .perfect z hn := by
      cases he : s (f i) with
      | perfect z hn => exact ⟨z,hn,rfl⟩
      | linear v hv =>
        have bad := tag i
        rw [he] at bad
        exact (Bool.false_ne_true bad).elim
    choose z hn eq using part
    apply (h.reindex f).perfect (size.reindex f) seed (fun i => w (f i)) z hn
    · intro i
      rw [sel,eq]
    exact (word.reindex f).congr fun i => congrArg (y (f i)).shapeWord (eq i)
  · intro β f tag
    have part (i : β) : ∃ (v : (y (f i)).b.M.V)
        (hv : (y (f i)).b.x.origin = some v), s (f i) = .linear v hv := by
      cases he : s (f i) with
      | linear v hv => exact ⟨v,hv,rfl⟩
      | perfect z hn => exact (tag i (by rw [he]; rfl)).elim
    choose v hv eq using part
    apply (h.reindex f).linear (size.reindex f) linear (fun i => w (f i)) v hv
    intro i
    rw [sel,eq]

theorem run (linear : LinearStage A) (seed : SeedStage A) :
    Layers.Plays Γ (fun i => (y i).log) (fun i => (y i).answer) := by
  have report := h.decision size
  apply Layers.Plays.ifTest (Tape.leading report)
  · intro β f tag
    have part (i : β) : ∃ (s : (y (f i)).b.x.Shape) (w : PLift (y (f i)).Wide),
        (y (f i)).outcome = .inr (s,w) := by
      cases he : (y (f i)).outcome with
      | inr p => exact ⟨p.1,p.2,rfl⟩
      | inl z =>
        have bad := tag i
        unfold Case.word at bad
        rw [he] at bad
        exact (Bool.false_ne_true bad).elim
    choose s w eq using part
    apply (h.reindex f).further (size.reindex f) linear seed s w eq
    apply ((report.reindex f).drop (Num.const _ 1)).congr
    intro i
    dsimp only [Function.comp_apply,Case.word]
    rw [eq]
    rfl
  · intro β f tag
    have part (i : β) : ∃ z, (y (f i)).outcome = .inl z := by
      cases he : (y (f i)).outcome with
      | inl z => exact ⟨z,rfl⟩
      | inr p => exact (tag i (by unfold Case.word; rw [he]; rfl)).elim
    choose z eq using part
    have out : Word (Γ.reindex f) (fun i => Solvable.reply (y (f i)).b.act (z i).answer) := by
      apply ((report.reindex f).drop (Num.const _ 1)).congr
      intro i
      dsimp only [Function.comp_apply,Case.word]
      rw [eq]
      rfl
    have finished := fun i => (y (f i)).completed (z i) (eq i)
    exact (Layers.Plays.done out).congr (fun i => (finished i).1.symm)
      (fun i => (finished i).2.symm)

end Given

theorem execute (linear : LinearStage (Scene.setup (main := main)))
    (seed : SeedStage (Scene.setup (main := main))) :
    Executes (Scene.setup (main := main)) := by
  intro α Γ y h
  exact h.run h.size linear seed

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM
