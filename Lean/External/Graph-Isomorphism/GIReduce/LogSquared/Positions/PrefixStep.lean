module

public import GIReduce.LogSquared.Positions.MarkLaw

@[expose] public section

/-!
# Extending a fixed frame by a vector or a covector
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Service GI.Position GI.Position.Batches GI.Position.WreathAction

open GI.FiniteAlgebra GI.FiniteAlgebra.Transport

namespace Prefix
variable {G I Q K : Type} [Group G] [Group K] [Group Q]
    (A : Named G I) (f : G →* Q)

abbrev Letter (i : I) := A.V i ⊕ A.covectors i

def push (x : A.Frame) (i : I) : Letter A i → A.Frame
  | .inl v => (⟨i,v⟩ :: x.1,x.2)
  | .inr v => (x.1,⟨i,v⟩ :: x.2)

theorem push_length (x : A.Frame) (i : I) (v : Letter A i) :
    A.length (push A x i v) = A.length x + 1 := by
  cases v <;> simp only [Named.length,push,List.length_cons] <;> omega

def turn (g : G) (i : I) : Letter A i → Letter A i
  | .inl v => .inl ((A.action i).act g v)
  | .inr v => .inr ((Movement.dual (A.action i)).act g v)

theorem push_shift (x : A.Frame) (g : G) (i : I) (v : Letter A i) :
    shifted A g (push A x i v) = push A (shifted A g x) i (turn A g i v) := by
  cases v <;> rfl

theorem row_shift (x : A.Frame) {g : G} (hg : g ∈ A.row x) :
    shifted A g x = x := by
  rw [A.row_eq,Subgroup.mem_inf,Tests.mem,Tests.mem] at hg
  unfold shifted
  apply Prod.ext
  · refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro v hv
    exact congrArg (Sigma.mk v.1) (show (A.action v.1).act g v.2 = v.2 from hg.1 v hv)
  · refine (List.map_congr_left (g := id) ?_).trans (List.map_id _)
    intro v hv
    exact congrArg (Sigma.mk v.1)
      (show (Movement.dual (A.action v.1)).act g v.2 = v.2 from hg.2 v hv)

theorem lock_push (x : A.Frame) (i : I) (v : Letter A i) :
    testRow A f x (some i) ≤ locked A f (push A x i v) := by
  intro g hg
  have h : g ∈ A.row x := hg.1.1
  have he := (Test.ker_iff (A.action i) g).mp hg.2
  refine ⟨?_,hg.1.2⟩
  change g ∈ A.row (push A x i v)
  rw [A.row_eq,Subgroup.mem_inf,Tests.mem,Tests.mem] at h ⊢
  cases v with
  | inl v =>
    exact ⟨List.forall_mem_cons.mpr ⟨he v,h.1⟩,h.2⟩
  | inr v =>
    have hd := (Movement.dual_iff (A.action i) g v).mpr (fun w => by rw [he,sub_self,map_zero])
    exact ⟨h.1,List.forall_mem_cons.mpr ⟨hd,h.2⟩⟩

end Prefix

end Mixed
end GI.LogSquared.Positions
end

