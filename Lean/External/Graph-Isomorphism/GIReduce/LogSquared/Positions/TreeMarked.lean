module

public import GIReduce.LogSquared.Positions.TreeMarks

@[expose] public section

/-!
# All admitted rows in the batch, with their inherited right action
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra Module
namespace Batch
variable {G I : Type} [Group G] (A : Named G I)

variable [DecidableEq I] (B : Finset I) (t m : ℕ)

def Index := {x : A.Frame // A.allowed t m x ∧ FrameTree.tags (A := A) x ⊆ B}

theorem tags_unchanged (g : G) (x : A.Frame) :
    FrameTree.tags (A := A) (Mixed.shifted A g x) = FrameTree.tags (A := A) x := by
  simp [FrameTree.tags,Mixed.shifted,List.map_map,Function.comp_def]

def onRows : RightAction G (Index A B t m) where
  act x g := ⟨Mixed.shifted A g x.val,allowed_move A x.property.1 g,
    (tags_unchanged A g x.val).le.trans x.property.2⟩
  act_one x := Subtype.ext ((marks A).act_one x.val)
  act_mul x g h := Subtype.ext ((marks A).act_mul x.val g h)

theorem onRows_stabilizer (x : Index A B t m) :
    (onRows A B t m).stabilizer x = A.row x.val := by
  rw [← marks_stabilizer]
  ext g
  exact ⟨fun h => congrArg Subtype.val (show (onRows A B t m).act x g = x from h),
    fun h => Subtype.ext h⟩

theorem silent_row (g : G) (hg : ∀ i ∈ B, ∀ v, (A.action i).act g v = v)
    (x : Index A B t m) : (onRows A B t m).act x g = x := by
  rw [← RightAction.mem_stabilizer,onRows_stabilizer,Named.row_eq,Subgroup.mem_inf,
    Tests.mem,Tests.mem]
  constructor
  · intro v hv
    exact hg v.1 (x.property.2 (Finset.mem_union_left _
      (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Sigma.fst) hv)))) _
  · intro v hv
    have hi := x.property.2 (Finset.mem_union_right _
      (List.mem_toFinset.mpr (List.mem_map_of_mem (f := Sigma.fst) hv)))
    exact (Movement.dual_iff _ _ _).mpr (fun w => by rw [hg v.1 hi w,sub_self,map_zero])

end Batch

end Mixed
end GI.LogSquared.Positions
end

