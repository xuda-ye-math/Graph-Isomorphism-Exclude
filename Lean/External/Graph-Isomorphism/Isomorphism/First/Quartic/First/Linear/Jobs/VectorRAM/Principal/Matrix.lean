module

public import GIReduce.Bound.Enumeration.Ordinary.Cells
public import GIReduce.Bound.Enumeration.Ordinary.Actions
public import GITheory.FPT.Classification
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Entries
public import Isomorphism.First.Quartic.First.Linear.Jobs.VectorRAM.Principal.Submit

@[expose] public section

/-!
# The displayed ambient matrix and the complete principal dialogue

The row-major encoding produced by the square loop is precisely the
matrix field of the validated input. Its header and both generator columns
are read from the original affine packet and the computed projection.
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

namespace Board

variable (z : Board A)

theorem matrix :
    z.packed = (Tables.Packet.matrixCodec z.y.x.parent.n z.rows).put
      (TablePacket.display z.b.act z.b.M.gens z.table.t).body.2 := by
  let c := (Payload.cosetCodec z.y.x.parent.n).option
  let f := fun i j => (z.C.entries z.cells i j).map (GeneratorCoset.project z.b.act)
  change Batch.packed (fun i => Batch.packed (fun j => c.put (f i j))) =
    (c.vector z.rows |>.vector z.rows).put f
  have e (i : z.Row) : Batch.packed (fun j => c.put (f i j)) =
      (c.vector z.rows).put (f i) := Batch.packed_codec c (f i)
  simp only [e]
  exact Batch.packed_codec (c.vector z.rows) f

end Board

variable {z : α → Board A}

namespace Known

variable (h : Known Γ z)

include h

theorem packet (w : Word Γ (fun i => (z i).packed)) :
    Word Γ (fun i => (z i).table.packet) := by
  have hc := TablePacket.columns (fun i => (z i).b.act) (fun i => (z i).b.M.gens)
    (fun i => (z i).table.t) h.data.degree h.length h.data.perms h.permuted
  have hm := w.congr (fun i => (z i).matrix)
  exact h.data.degree.put.append (h.length.put.append (Word.append hc hm))

theorem play (compute : Grid.Computes A) (g : Leaves A) :
    Layers.Plays Γ (fun i => (z i).root.log (z i).plan) (fun i => (z i).result) := by
  simp only [Board.log_eq,Board.result_eq]
  apply (h.grid g).bind
  exact fun e w => compute (h.reindex e).input (fun i => (z (e i)).table)
    ((h.reindex e).packet w)

end Known

theorem linear (compute : Grid.Computes A) (g : Leaves A) : LinearStage A := by
  intro α Γ y h _ p source target
  let z : α → Board A := fun i => ⟨y i,p i⟩
  have known : Known Γ z := ⟨h,source,target⟩
  exact known.play compute g

end Screen

end Endgame

end GI.Quartic.Large.Linear.Jobs.VectorRAM

