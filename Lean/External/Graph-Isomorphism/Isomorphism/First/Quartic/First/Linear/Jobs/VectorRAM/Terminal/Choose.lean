module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Terminal.Setup
public import Isomorphism.First.Quartic.Ordinary.Layers.Compose

@[expose] public section

/-!
# Combining the small and large cyclic-index scripts

On a small index the endpoint returns the shortened merged coset and
never asks another question. On overflow its transcript is exactly
the affine dispatch translated by the installed short-query limits.
The order condition below is internal to the physical representation
and will be supplied by the provenance of the visited vector job.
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

open GI.Quartic.OrdinaryRAM.Regular

def Indexed (T : Schedule) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Scene T), Input Γ x →
    (∀ i, (x i).N.points.Nodup) →
    Layers.Plays Γ (fun i => (x i).sample.log) (fun i => (x i).sample.answer)

def Small (T : Schedule) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Scene T), Input Γ x →
    (∀ i, (x i).N.points.Nodup) → Num Γ (fun i => (x i).size ^ 12) →
    ∀ h : ∀ i, (x i).reps ≠ [], Word Γ (fun i => (x i).smallWord (h i))

def Overflow (main : GI.CFSG.Factors) : Prop :=
  ∀ {α : Type} {Γ : Context α} (x : α → Scene (actual main)), Input Γ x →
    (∀ i, (x i).N.points.Nodup) → Num Γ (fun i => (x i).size ^ 12) →
    (∀ i, (x i).reps = []) →
    Layers.Plays Γ (fun i => (x i).setup.overflow.log) (fun i => (x i).setup.overflow.answer)

theorem choose (small : Small (actual main)) (large : Overflow main) : Indexed (actual main) := by
  intro α Γ x h ordered
  have bound := h.limit
  let P := fun i => (x i).reps ≠ []
  refine Layers.Plays.cases (P := P) (h.small bound) ?_ ?_
  · let f := @Subtype.val α P
    have eq := fun i : Subtype P => (x (f i)).setup.small i.property
    have w := small (fun i => x (f i)) (h.reindex f) (fun i => ordered (f i))
      (bound.reindex f) (fun i => i.property)
    apply (Layers.Plays.done w).congr
    · intro i
      rw [(x (f i)).sample_eq]
      exact (eq i).1.symm
    · intro i
      rw [(x (f i)).sample_eq]
      exact (eq i).2.symm
  · let f := @Subtype.val α (fun i => ¬P i)
    have he : ∀ i, (x (f i)).reps = [] := fun i => not_ne_iff.mp i.property
    have eq := fun i => (x (f i)).setup.large (he i)
    have play := large (fun i => x (f i)) (h.reindex f) (fun i => ordered (f i))
      (bound.reindex f) he
    apply play.congr
    · intro i
      rw [(x (f i)).sample_eq]
      exact (eq i).1.symm
    · intro i
      rw [(x (f i)).sample_eq]
      exact (eq i).2.symm

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

