module

public import Isomorphism.LogSquared.RelativeRAM.Table.Spot

@[expose] public section

/-! # Rebasing both permutation columns before the alignment search -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 820000
namespace GI.LogSquared.Wide.Wire.RelativeRun

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.RAM.First.Quartic.Inflation
open GI.RAM.Quartic GI.RAM.Quartic.Focus GI.Faithful GI.Faithful.Ordinary
open GI.Quartic.OrdinaryRAM GI.Quartic.OrdinaryRAM.Regular.Layers
open GI.LogSquared.Feedback GI.LogSquared.Wide.Focused

open GI.Tables GI.Tables.Fixed GI.Faithful.Ordinary.Table.Local
open GI.Vector.Homogeneous.Terminal

open GI.Graph.FirstPlans.Frame.Layers (header columns alignOutput)
open GI.Graph.FirstPlans.Frame.Layers.Align (bundle wire_eq output_wire)
open GI.RAM.ShortRead

variable {α : Type} {Γ : Formula.Context α} {s : α → Spot}

structure Marked (Γ : Formula.Context α) (s : α → Spot) : Prop where
  data : ContextData Γ (fun i => (s i).x) (fun i => (s i).z)
  word : Word Γ (fun i => (s i).board.word)
  left : Num Γ (fun i => (s i).a.val)
  right : Num Γ (fun i => (s i).b.val)

namespace Marked
variable (k : Marked Γ s)
include k

theorem pull {β : Type} {Δ : Formula.Context β} {e : β → α} (inc : Inclusion Γ Δ e) :
    Marked Δ (fun i => s (e i)) :=
  ⟨k.data.pull inc,k.word.weaken inc,k.left.weaken inc,k.right.weaken inc⟩

theorem size : Num Γ (fun i => (s i).x.s) := k.data.source.arena.degree

theorem parents : Num Γ (fun i => (s i).board.arity (s i).large) :=
  Atlas.Board.count (b := fun i => (s i).board) k.word (fun i => (s i).large)

theorem actions : Scan.Batch Γ (fun i => columns (s i).R (s i).σ) :=
  parent_columns (b := fun i => (s i).board) k.data k.word (fun i => (s i).large)

theorem wire : Word Γ (fun i => (s i).pair.wire) := by
  let h := fun i => (s i).large
  have cl := Atlas.Board.labels (b := fun i => (s i).board) k.word h
  have up : Word Γ (fun i => header (s i).R (s i).σ) :=
    k.size.put.append (k.parents.put.append k.actions)
  have base := rebase (b := fun i => (s i).board) k.data k.word
  exact (k.left.put.append (k.right.put.append (up.append (cl.append base)))).congr
    (fun i => (wire_eq (s i).R (s i).p (s i).a (s i).b (s i).c).symm)

theorem raw : Word Γ (fun i => (s i).raw.encode) := by
  have out := First.Align.Bundle.output_word (z := fun i => (s i).pair) k.wire
  apply (out.drop (Num.const Γ 1)).congr
  intro i
  rw [(s i).paired]
  rfl

theorem arity : Num Γ (fun i => (s i).q) :=
  (k.raw.field (Num.const _ 1)).congr (fun i => by
    rw [First.Blocks.Raw.encode,field_succ,field_zero])

end Marked

end GI.LogSquared.Wide.Wire.RelativeRun
end
