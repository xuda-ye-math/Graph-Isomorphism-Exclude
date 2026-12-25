module

public import Isomorphism.LogSquared.FrameRAM.CorePresent
public import GIReduce.LogSquared.Positions.TreePassiveZero

@[expose] public section

/-! # Test both endpoints before the batch comparisons -/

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

open GI.Tables.Subset
open scoped _root_.Classical

theorem Data.atZero (h : Data Γ a)
    (z : ∀ i, ¬ ((a i).left ≠ 0 ∧ (a i).right ≠ 0)) : Solved Γ a := by
  have x := Elimination.vanishes (fun i => (a i).tape) (fun i => (a i).left) h.left
  have y := Elimination.vanishes (fun i => (a i).tape) (fun i => (a i).right) h.right
  apply solvedSplit (bit_and x y)
  · let e := @Subtype.val α (fun i => (a i).left = 0 ∧ (a i).right = 0)
    have one : Scan.Table (Γ.reindex e) (fun i => (a (e i)).act 1) :=
      Word.congr (Scan.Table.identity (h.degree.reindex e)) fun i =>
        congrArg (Codec.permutation _).put (map_one (a (e i)).act).symm
    refine ⟨fun i => whole (a (e i)).seeds, (Word.bit _ true).append
      (Word.append (h.seeds.reindex e) one),?_⟩
    intro i
    refine (whole_correct (a i.val).seed_top).trans (Set.eq_univ_of_forall ?_).symm
    intro g
    refine ⟨1,show (a i.val).v.q.task.move g 1 (a i.val).left = (a i.val).right from ?_⟩
    rw [i.property.1,i.property.2,map_zero]
  refine ⟨fun _ => none,Word.bit _ false,?_⟩
  intro i
  refine (Set.eq_empty_of_forall_notMem ?_).symm
  intro g hg
  have eq := zero_status (a i.val).v.q.task (a i.val).left (a i.val).right hg
  exact z i.val ⟨fun t => i.property ⟨t,eq.mp t⟩,fun t => i.property ⟨eq.mpr t,t⟩⟩

def live (v : Node) := v.left ≠ 0 ∧ v.right ≠ 0

theorem Data.fromLive (h : Data Γ a)
    (next : Solved (Γ.reindex (@Subtype.val α (fun i => (a i).live))) (fun i => a i.val)) :
    Solved Γ a := by
  have x := Elimination.vanishes (fun i => (a i).tape) (fun i => (a i).left) h.left
  have y := Elimination.vanishes (fun i => (a i).tape) (fun i => (a i).right) h.right
  refine solvedSplit (bit_and (bit_not x) (bit_not y)) next ?_
  exact (h.pull (e := Subtype.val) ⟨id,fun _ _ => rfl⟩).atZero fun i => i.property

end Node

end GI.LogSquared.FrameRAM
end
