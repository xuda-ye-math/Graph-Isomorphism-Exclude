module

public import GIReduce.LogSquared.Positions.TreeReturn
public import GITheory.LogSquared.Positions.LockedMove

@[expose] public section

/-!
# The actual action on primal and dual lists agrees with the named row subgroup
-/

noncomputable section
namespace GI.LogSquared.Positions
namespace Mixed
open GI.Position GI.Position.Batches

open GI.FiniteAlgebra Module
namespace Batch
variable {G I : Type} [Group G] (A : Named G I)

def marks : RightAction G A.Frame where
  act x g := Mixed.shifted A g x
  act_one x := by
    simp [Mixed.shifted,LinearRight.act_one]
  act_mul x g h := by
    simp [Mixed.shifted,List.map_map,Function.comp_def,LinearRight.act_mul]

theorem list_fixed {J : Type} {V : J → Type} (f : ∀ j, V j → V j)
    (xs : List (Σ j, V j)) :
    xs.map (fun x => Sigma.mk x.1 (f x.1 x.2)) = xs ↔
      ∀ x ∈ xs, f x.1 x.2 = x.2 := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.cons.injEq,ih,List.forall_mem_cons]
    exact and_congr_left' (Sigma.mk.inj_iff.trans (by simp))

theorem marks_stabilizer (x : A.Frame) :
    (marks A).stabilizer x = A.row x := by
  ext g
  rw [A.row_eq,Subgroup.mem_inf,Tests.mem,Tests.mem,RightAction.mem_stabilizer]
  change Mixed.shifted A g x = x ↔ _
  rw [Mixed.shifted,Prod.mk.injEq]
  exact and_congr (list_fixed (V := A.V) (fun i => (A.action i).act g) x.1)
    (list_fixed (V := A.covectors) (fun i => (Movement.dual (A.action i)).act g) x.2)

theorem allowed_move {t m : ℕ} {x : A.Frame} (h : A.allowed t m x) (g : G) :
    A.allowed t m (Mixed.shifted A g x) := by
  obtain ⟨z,l,hz,hl,hv,rfl⟩ := h
  refine ⟨Mixed.shifted A g z,(Mixed.shifted A g (l,[])).1,by rwa [Mixed.shifted_length],
    by simpa [Mixed.shifted] using hl,?_,by simp [Named.attach,Mixed.shifted]⟩
  rcases hv with rfl | ⟨i,hi⟩
  · exact Or.inl rfl
  · refine Or.inr ⟨i,fun v hv => ?_⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hv
    exact hi w hw

end Batch

end Mixed
end GI.LogSquared.Positions
end

