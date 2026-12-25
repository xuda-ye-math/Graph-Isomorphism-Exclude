module

public import Isomorphism.LogSquared.FrameRAM.MarkRestrict
public import GIReduce.LogSquared.Positions.TreeRowSchedule

@[expose] public section

/-! # Generate the subgroup fixing every visible row and enumerate its translates -/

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

abbrev silent := b.K.subgroupOf b.group
abbrev repr := b.node.act.comp b.group.subtype
abbrev Mark := Batch.Index b.node.axes b.B b.node.z.t Test.familyCap

theorem included : b.K ≤ b.group := Batch.included b.R b.K b.node.left

def kernel := liftList b.group b.s (b.correct.le.trans b.included)

theorem generates : listGroup b.kernel = b.silent := by
  rw [kernel,liftList_eq,b.correct]

theorem fixedMark (g : b.group) (hg : g ∈ b.silent) (x : b.Mark) :
    b.marks.act x g = x :=
  Passive.kernel_fixes b.node.axes b.node.passiveMap b.node.labels b.node.detects b.B b.R
    b.node.left _ _ (Passive.through _ _) g hg x

variable (n : ℕ)
theorem bound (hn : b.K.index ≤ n) : b.silent.index ≤ n := by
  have _ := Finite.of_injective _ b.node.faithful
  exact (Nat.le_mul_of_pos_right _ b.group.index_pos).trans
    ((Subgroup.relIndex_mul_index b.included).le.trans hn)

variable {b} (z : b.Hit)

def Hit.reps := tails b.silent (fun g => decide (g ∈ b.silent))
  (fun _ => decide_eq_true_iff) z.success.gens n

theorem Hit.cover (hn : b.K.index ≤ n) :
    (z.reps n).length ≤ n ∧ Covers b.silent (z.reps n) := by
  have _ := Finite.of_injective _ b.node.faithful
  exact tails_spec _ _ _ _ _ z.success.top (b.bound n hn)

end Sheet

end Node

end GI.LogSquared.FrameRAM
end
