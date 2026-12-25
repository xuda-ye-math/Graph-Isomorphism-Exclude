module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Small.Shift
public import GIMachine.Quartic.Affine.Merged.Merge

@[expose] public section

/-!
# The complete small-index terminal

The replies are concatenated in the order of the computed right
transversal. The same merge and the same final sifting pass as in the
semantic algorithm are applied to this list. No oracle request occurs
on this side of the threshold.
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

variable {x : α → Scene T}

open GI.FiniteAlgebra.Dispatch (Result)

namespace Scene

variable (x : Scene T)

abbrev replies := x.reps.map x.translated
abbrev ordered (h : x.N.points.Nodup) := Regular.Layers.Affine.Build.view x.N h
abbrev orderedView (h : x.N.points.Nodup) := Affine.Nonprincipal.view (x.ordered h)

theorem shortened (nodup : x.N.points.Nodup) (h : x.reps ≠ []) :
    ((GeneratorCoset.merge x.replies).map fun z =>
      ⟨(x.orderedView nodup).D.reduce z.generators,z.rep⟩) = x.merged h := by
  change _ = (GeneratorCoset.merge
    ((x.reps.map (Result.collect x.H x.child)).map Prod.fst)).map _
  rw [List.map_map]
  rfl

end Scene

namespace Input

variable (h : Input Γ x) (ordered : ∀ i, (x i).N.points.Nodup)
    (bound : Num Γ (fun i => (x i).size ^ 12)) (ok : ∀ i, (x i).reps ≠ [])

include h ordered bound ok

theorem stream :
    Word Γ (fun i => Codec.nat.put (x i).replies.length ++
      (x i).replies.flatMap (vectorReply (x i).N)) := by
  let l := fun i => (x i).reps
  let f := fun i g => cover (x i).N g
  let n := fun i => (l i).length
  have r := h.representatives bound ok
  have hn := Atom.Probe.count (l := l) (f := f) r
  have ht := Atom.Probe.entries (l := l) (f := f) r h.core.data.degree
  have data := (h.liftFin n).translated (fun z => ordered z.1) (fun z => (l z.1).get z.2) ht
  have payload := Restrict.flatMap_word (l := l)
    (f := fun i g => vectorReply (x i).N ((x i).translated g)) hn data
  apply (hn.put.append payload).congr
  intro i
  simp only [l,Scene.replies,List.length_map,List.flatMap_map]

theorem merge :
    Word Γ (fun i => vectorReply (x i).N (GeneratorCoset.merge (x i).replies)) := by
  apply (Listed.Merge.raw_word h.core.data.degree (h.stream ordered bound ok)).congr
  intro i
  exact Affine.Merged.raw ((x i).ordered (ordered i)) (x i).replies

theorem solve : Word Γ (fun i => (x i).smallWord (ok i)) := by
  let v := fun i => (x i).orderedView (ordered i)
  have visible : Word Γ (fun i => Solvable.reply (v i).act
      (GeneratorCoset.merge (x i).replies)) := by
    apply (h.merge ordered bound ok).congr
    intro i
    dsimp only [v,Scene.orderedView]
    rw [Affine.Nonprincipal.view_act]
    rfl
  apply (Affine.Nonprincipal.shorten v (fun i => GeneratorCoset.merge (x i).replies)
    h.core.data.degree visible).congr
  intro i
  dsimp only [v,Scene.orderedView]
  rw [Affine.Nonprincipal.view_act]
  exact congrArg (Solvable.reply (cover (x i).N)) ((x i).shortened (ordered i) (ok i))

end Input

theorem small_terminal : Small T :=
  fun _ h ordered bound ok => h.solve ordered bound ok

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

