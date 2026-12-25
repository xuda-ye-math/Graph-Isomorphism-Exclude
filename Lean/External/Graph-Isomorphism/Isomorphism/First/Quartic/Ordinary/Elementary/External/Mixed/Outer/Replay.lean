module

public import GIReduce.Table.Subset.Solve

@[expose] public section

/-!
# Replacing the recursive subset solver by exact full-table passes

The recursive cache omits the large subsets. A level of depth m examines
only sets of size at most 2^m on each side, so its cache may be completed
by evaluating the same child at every offset. Translating inputs by union
commutes with these completed passes. Thus the full recursion is an
iteration of a single bottom pass with the original ordered output.
-/

noncomputable section

namespace GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer

open GI.FiniteAlgebra.Transport GI.Position.Batches.Coupling GI.Tables.Subset

variable {G X : Type} [Group G] [DecidableEq X] [Fintype X]
    (ρ : RightAction G X) (d : Domain X) (s : List G) (f : ∀ q : Pair G, q.Reply)

theorem extensional (m : ℕ) (c e : Cells G (Finset X))
    (eq : ∀ I J : Finset X, I.card ≤ 2^m → J.card ≤ 2^m → c I J = e I J) :
    (level ρ d s m c).run f = (level ρ d s m e).run f := by
  induction m generalizing c e with
  | zero =>
    have he : pointCells c = pointCells e := funext fun i => funext fun j =>
      eq {i} {j} (by simp) (by simp)
    rw [level,level,one,one,he,eq ∅ ∅ (by simp) (by simp)]
  | succ m ih =>
    rw [level,level,Query.run_bind,Query.run_bind]
    apply ih
    intro I J hi hj
    have a := (mem_choices _ d.full).mpr hi
    have b := (mem_choices _ d.full).mpr hj
    rw [read_cell _ _ _ _ _ a b,read_cell _ _ _ _ _ a b]
    apply ih
    intro P Q hp hq
    rw [pow_succ'] at eq
    apply eq (I ∪ P) (J ∪ Q)
    · exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hi hp).trans_eq (two_mul _).symm)
    exact (Finset.card_union_le _ _).trans ((Nat.add_le_add hj hq).trans_eq (two_mul _).symm)

def pass (c : Cells G (Finset X)) : Cells G (Finset X) :=
  fun I J => (one ρ d s (subcells c (I,J))).run f

theorem commutes (j : ℕ) (c : Cells G (Finset X)) (I J : Finset X) :
    (pass ρ d s f)^[j] (subcells c (I,J)) = subcells ((pass ρ d s f)^[j] c) (I,J) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    funext P Q
    unfold pass subcells
    simp only [Finset.union_assoc]

theorem replay (m : ℕ) (c : Cells G (Finset X)) :
    (level ρ d s m c).run f = ((pass ρ d s f)^[2^m] c) ∅ ∅ := by
  induction m generalizing c with
  | zero =>
    rw [pow_zero,Function.iterate_one,level,pass]
    unfold subcells
    simp only [Finset.empty_union]
  | succ m ih =>
    rw [level,Query.run_bind]
    trans (level ρ d s m ((pass ρ d s f)^[2^m] c)).run f
    · apply extensional
      intro I J hi hj
      rw [read_cell _ _ _ _ _ ((mem_choices _ d.full).mpr hi)
        ((mem_choices _ d.full).mpr hj),ih,commutes]
      simp only [subcells,Finset.union_empty]
    rw [ih,pow_succ',two_mul,Function.iterate_add_apply]

end GI.RAM.First.Quartic.Inflation.Affine.Mixed.Outer
