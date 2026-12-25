module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Dispatch.Linear
public import Isomorphism.First.Quartic.Ordinary.Elementary.External.Zero
public import Isomorphism.First.Quartic.Ordinary.Layers.Batch.Square

@[expose] public section

/-!
# The principal branch of a relative vector call

The restriction and chief series are those of the recorded descent.
Keeping the response function fixed makes it possible to identify every
cell of the batch and its ordered transcript before encoding the matrix.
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

structure Board (A : Settings T) where
  y : Case A
  pair : y.b.M.VectorPair

namespace Board

variable (z : Board A)

abbrev root := z.y.root
abbrev b := z.y.b
abbrev setup := A z.y.x
abbrev model := (Setup.site (x := z.y.x)).S.models
abbrev D := GI.Vector.Affine.Frame.Chief.descend z.b.M z.y.simple z.b.positive
abbrev C := z.D.last
abbrev u := z.b.act.comp z.C.embed
abbrev v := view z.b.view z.C
abbrev Row := z.C.Row
abbrev rows := z.C.reps.length
abbrev left (i : z.Row) := z.C.row z.pair.source i
abbrev right (i : z.Row) := z.C.row z.pair.target i

abbrev plan := (z.y.linear z.pair).body
abbrev result := z.y.emits z.plan
abbrev child := Principal.child z.b.i z.C
abbrev one := Principal.Enumeration.leaf z.y.x.hd z.model z.setup.uniform z.child
  (z.C.bounds z.b.bounds) z.D.series
abbrev ask (p : z.C.child.VectorPair) := (z.one p).body
abbrev batch := (z.C.batch z.pair.source z.pair.target).substitute z.ask
abbrev cells := z.batch.run z.root.respond
abbrev entry (i j : z.Row) := Solvable.reply z.b.act (z.C.entries z.cells i j)
abbrev packed := Batch.packed (fun i => Batch.packed (z.entry i))

theorem exact (p : z.C.child.VectorPair) : p.Good ((z.ask p).run z.root.respond) :=
  z.root.valid (z.one p)

theorem good : z.C.GoodGrid z.pair.source z.pair.target z.cells :=
  z.root.valid (Principal.Enumeration.collect z.setup.uniform z.b.i z.b.bounds z.C z.pair
    z.y.x.hd z.model z.D.series)

variable (i j : z.Row)

abbrev cell := (z.C.child.onePair (z.left i) (z.right j)).substitute z.ask

theorem requests : z.batch.requests z.root.respond = z.C.pairs.flatMap
    (fun p => (z.cell p.1 p.2).requests z.root.respond) := by
  unfold batch
  erw [Query.requests_substitute,GI.Vector.Affine.Frame.Restriction.batch,
    Tables.Collect.requests,List.flatMap_assoc]
  apply congrArg (fun f => z.C.pairs.flatMap f)
  funext p
  unfold cell
  erw [Query.requests_substitute]
  rfl

theorem cell_value : z.cells (i,j) = (z.cell i j).run z.root.respond := by
  unfold cells batch cell
  erw [Query.run_substitute,Query.run_substitute]
  exact Tables.Collect.at_index _ _ _ _ (z.C.covers i j)

theorem cell_log :
    z.C.pairs.flatMap (fun p => z.root.log (z.cell p.1 p.2)) = z.root.log z.batch := by
  unfold Traversal.Root.log
  rw [z.requests,List.flatMap_assoc]

end Board

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

