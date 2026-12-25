module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Known

@[expose] public section

/-!
# Execution of the ordered square of projected pairs

The leaf evaluator receives only a nonzero pair, with its two coordinate
rows. A singular pair uses the explicit full or empty answer. Both paths
are conjugated into the parent action before the next cell is visited.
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

open Layers
open Affine.Induced

def Leaves (A : Settings T) : Prop :=
  ∀ {α : Type} {Γ : Context α} {z : α → Board A}, Known Γ z →
    ∀ y : ∀ i, (z i).C.child.VectorPair,
      Word Γ (fun i => Elimination.row (z i).C.child.coords.tests (y i).source) →
      Word Γ (fun i => Elimination.row (z i).C.child.coords.tests (y i).target) →
      Layers.Plays Γ (fun i => (z i).root.log ((z i).ask (y i)))
        (fun i => Solvable.reply (z i).u (((z i).ask (y i)).run (z i).root.respond))

variable {z : α → Board A}

namespace Known

variable (h : Known Γ z) (a b : ∀ i, (z i).Row)
    (ha : Num Γ (fun i => (a i).val)) (hb : Num Γ (fun i => (b i).val))

include h ha hb

theorem localCell (g : Leaves A) :
    Layers.Plays Γ (fun i => (z i).root.log ((z i).cell (a i) (b i)))
      (fun i => Solvable.reply (z i).u ((z i).cells (a i,b i)).data) := by
  let p := fun i => (z i).trivial (a i) (b i)
  apply Layers.Plays.cases (h.trivial a b ha hb)
  · let e := @Subtype.val α p
    have h0 := shortReply (h.last.child.reindex e) (fun i => (z (e i)).v)
      (fun i => (z (e i)).left (a (e i))) (fun i => (z (e i)).right (b (e i)))
      ((h.left a ha).reindex e) ((h.right b hb).reindex e)
    have he := fun i => (z (e i)).degenerate (a (e i)) (b (e i)) i.property
    exact (Layers.Plays.done h0).congr (fun i => (he i).1.symm)
      (fun i => congrArg (Solvable.reply (z (e i)).u) (he i).2.symm)
  let e := @Subtype.val α (fun i => ¬p i)
  let y := fun i => (z (e i)).request (a (e i)) (b (e i)) i.property
  apply (g (h.reindex e) y ((h.left a ha).reindex e) ((h.right b hb).reindex e)).congr
  · exact fun i => (z (e i)).child_log (a (e i)) (b (e i)) i.property
  exact fun i => congrArg (Solvable.reply (z (e i)).u)
    ((z (e i)).child_answer (a (e i)) (b (e i)) i.property).symm

theorem entry (g : Leaves A) :
    Layers.Plays Γ (fun i => (z i).root.log ((z i).cell (a i) (b i)))
      (fun i => (z i).entry (a i) (b i)) := by
  apply (h.localCell a b ha hb g).finish
  intro β e hw
  exact lifted (h.data.reindex e) (fun i => (z (e i)).b.view) (h.reindex e).last
    (fun i => a (e i)) (fun i => b (e i)) (ha.reindex e) (hb.reindex e)
    (fun i => (z (e i)).cells (a (e i),b (e i))) hw

omit ha hb in
theorem grid (g : Leaves A) :
    Layers.Plays Γ (fun i => (z i).root.log (z i).batch) (fun i => (z i).packed) := by
  let l := fun i a b => (z i).root.log ((z i).cell a b)
  have all : Batch.Pairs Γ (n := fun i => (z i).rows) l (fun i => (z i).entry) := by
    intro β Δ e r he a b ha hb
    exact (h.pull e r he).entry a b ha hb g
  exact (Layers.Plays.square h.length all).congr (fun i => (z i).cell_log) (fun _ => rfl)

end Known

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

