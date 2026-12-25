module

public import Isomorphism.LogSquared.FrameRAM.MarkTails

@[expose] public section

/-! # Use one small transversal per source row instead of branching over all silent cosets -/

noncomputable section
set_option autoImplicit false
namespace GI.LogSquared.FrameRAM

open GI.RAM GI.RAM.Formula GI.RAM.First GI.RAM.First.Image GI.Faithful
open GI.RAM.First.Quartic.Inflation GI.RAM.Quartic GI.FiniteAlgebra Module
open GI.LogSquared.Positions.Mixed GI.LogSquared.Positions.Mixed.Passive
open GI.FiniteAlgebra.Transport GI.Position.Batches

variable {α : Type} {Γ : Formula.Context α}

namespace Node
attribute [local instance] restrict tower
variable {a : α → Node}

open GI.Service GI.LogSquared.Positions
open GI.LogSquared.Wide.Wire.CoordinatePlay.PrefixRead
open scoped _root_.Classical
namespace Sheet
variable (b : Sheet)

abbrev stop (x : b.Mark) := b.marks.stabilizer x
variable {b} {l : List b.node.v.P.I} (D : b.node.Book l)

abbrev roster := D.rows b.B b.node.z.t Test.familyCap

theorem stop_bound (x : b.Mark) :
    (b.stop x).index ≤ (roster (b := b) D).length := by
  let _ := Fintype.ofList (roster (b := b) D) (D.all _ _ _)
  rw [show (b.stop x).index = (b.marks.stabilizer x).index from rfl]
  apply (GI.Selection.index_stabilizer b.marks x).trans
  rw [Nat.card_eq_fintype_card]
  exact Fintype.card_le_of_surjective _ (show Function.Surjective
    (roster (b := b) D).get from fun y => List.mem_iff_get.mp (D.all _ _ _ y))
    |>.trans_eq (Fintype.card_fin _)

variable (w : b.Hit) (x : b.Mark)

def Hit.turns := tails (b.stop x) (fun g => decide (g ∈ b.stop x))
  (fun _ => decide_eq_true_iff) w.success.gens (roster (b := b) D).length

theorem Hit.visits : (w.turns D x).length ≤ (roster (b := b) D).length ∧
    Covers (b.stop x) (w.turns D x) := by
  have _ := Finite.of_injective _ b.node.faithful
  exact tails_spec _ _ _ _ _ w.success.top (stop_bound D x)

def Hit.stabilizers := smallGenerators (b.stop x) (fun g => decide (g ∈ b.stop x))
  (fun _ => decide_eq_true_iff) w.success.gens (roster (b := b) D).length

theorem Hit.stabilizes : listGroup (w.stabilizers D x) = b.stop x := by
  have _ := Finite.of_injective _ b.node.faithful
  exact (smallGenerators_spec _ _ _ _ _ w.success.top (stop_bound D x)).1

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
