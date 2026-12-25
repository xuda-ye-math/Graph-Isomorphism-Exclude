module

public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Lifted.Cells
public import Isomorphism.First.Quartic.First.Linear.Jobs.Table.Listed

@[expose] public section

/-!
# Aligning the parent pair at the original cutoff

The input scale is only used as a cap for producing smaller numbers.
Both parts of the scan threshold come from the true image parameter.
The degree of the covering presentation never enters an exponent.
-/

noncomputable section

namespace GI.Quartic.TableRAM.Lifted

open GI.RAM GI.RAM.Formula GI.Faithful GI.Tables
open GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.Vector.Homogeneous.Terminal

open GI.RAM.First GI.RAM.First.Blocks.Greedy
open GI.Graph.FirstPlans.Frame.Layers.Align (wire_eq)

variable {α β : Type} {Γ : Context α} {Δ : Context β} {x : α → Instance}
variable {z : ∀ i, Target (x i)}

namespace Data

variable (h : Data Γ x)
include h

theorem price : Num Γ (fun i => (Scales.mk (x i).d).P) := by
  apply (Cap.capped h.scale (Cap.square h.degree)).congr
  intro i
  exact min_eq_right (GI.Enumeration.request_le_work (x i).hd)

theorem measure : Num Γ (fun i => (x i).t.measure (x i).R) :=
  (Num.const Γ 16).add h.input.length

theorem cutoff : Num Γ (fun i => Row.Enumeration.cap (x i).d ((x i).t.measure (x i).R)) :=
  (Cap.fixed_power h.price 11).mul (Cap.fixed_power h.measure 11)

end Data

namespace Given

variable (h : Given Γ x z)
include h

theorem size : Num Γ (fun i => (x i).s) :=
  (read (x := fun i => (x i).session) h.input).1.degree

theorem aligned : Word Γ (fun i => (z i).focus.pair.wire) := by
  let h₂ := fun i => (z i).large
  have cl := Session.Board.labels h₂ h.board
  have up := Session.Board.induced h₂ h.board
  exact (h.left.put.append (h.right.put.append (up.append (cl.append h.board)))).congr
    (fun i => (wire_eq (x i).R (z i).focus.p (z i).a (z i).b (z i).focus.c).symm)

theorem raw : Word Γ (fun i => (z i).focus.raw.encode) := by
  have out := First.Align.Bundle.output_word (z := fun i => (z i).focus.pair) h.aligned
  apply (out.drop (Num.const Γ 1)).congr
  intro i
  rw [(z i).focus.paired]
  rfl

theorem arity : Num Γ (fun i => (z i).focus.q) :=
  (h.raw.field (Num.const _ 1)).congr (fun i => by
    rw [First.Blocks.Raw.encode,field_succ,field_zero])

theorem stabilizers : Scan.Batch Γ (fun i => (z i).focus.raw.stabilizers) := by
  let v := fun i => (z i).focus.instanceData
  have b : Word Γ (fun i => (v i).wire) := h.raw
  exact (Restrict.before_word (columns_word b) (matrix_word b)).congr
    (fun i => Restrict.before_append _ _)

end Given

end GI.Quartic.TableRAM.Lifted
