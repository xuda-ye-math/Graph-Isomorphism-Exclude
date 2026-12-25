module

public import GITheory.Table.Subset.Nodes
public import GIReduce.Table.Subset.Recursive

@[expose] public section

/-!
# Subset tables by exponentially many coset intersections

The service only receives pairs of nonempty cosets in the given group.
No faithfulness, classification input or auxiliary actions are required.
-/

namespace GI.Tables.Subset

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling

variable {G X : Type*} [Group G] [DecidableEq X] [Fintype X]
  (ρ : RightAction G X) (d : Domain X) (s : List G) (c : Cells G (Finset X))
  (f : ∀ q : Pair G, q.Reply)

theorem level_count (m : ℕ) :
    ((level ρ d s m c).requests f).length ≤ nodes d.points m * 2^(5*Fintype.card X+1) := by
  induction m generalizing c with
  | zero =>
    rw [nodes,one_mul,level]
    exact one_count _ _ _ _ _
  | succ m ih =>
    rw [nodes,level,Query.requests_bind,List.length_append,mul_assoc,add_mul,one_mul]
    exact Nat.add_le_add (save_count _ _ _ (fun _ => ih _)) (ih _)

def solve := level ρ d s (Nat.clog 2 d.points.length) c

theorem points_length : d.points.length = Fintype.card X := by
  rw [← List.toFinset_card_of_nodup d.distinct]
  have h : d.points.toFinset = Finset.univ :=
    Finset.eq_univ_of_forall fun x => List.mem_toFinset.mpr (d.full x)
  rw [h,Finset.card_univ]

theorem solve_exact (hs : listGroup s = ⊤) (hc : Rectangle (meaning c)) :
    answers ((solve ρ d s c).run f) = Matches (action ρ) (meaning c) := by
  rw [solve,sound _ _ _ _ hs _ c (good_all _ hc _)]
  ext g
  refine ⟨fun h i => h i ?_,fun h i _ => h i⟩
  rw [points_length]
  exact i.card_le_univ.trans (Nat.le_pow_clog (by decide) _)

theorem solve_count :
    ((solve ρ d s c).requests f).length ≤ 2^(20*Fintype.card X + 7) := by
  refine (level_count ρ d s c f _).trans ((Nat.mul_le_mul_right _ (nodes_binary _)).trans ?_)
  rw [points_length,← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem solve_short : GI.Position.BudgetTest.Short ((solve ρ d s c).run f) :=
  level_short _ _ _ _ _ _

end GI.Tables.Subset
