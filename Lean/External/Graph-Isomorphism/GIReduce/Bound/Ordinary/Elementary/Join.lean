module

public import GIReduce.Bound.Ordinary.Elementary.Follow
public import GIReduce.Bound.Ordinary.Elementary.Leaves

@[expose] public section

/-!
# Composition at an invariant cut

Both children have positive dimension. Their two unused node charges
pay for the current cut and leave one charge unused for its parent.
-/

noncomputable section

namespace GI.Vector.Affine.Large.Plan

variable {p d k s b : ℕ} [Fact p.Prime] {P : Type} [Fintype P]
    {M N : Frame.{0,0} p P d} (x : Job N) (C : N.Cut)

theorem budget_sum :
    budget d s b C.upper.dimension + budget d s b C.lower.dimension =
    budget d s b N.dimension := by
  have hn : 0 < N.dimension := lt_trans C.upper_pos C.upper_lt
  rw [budget,budget,budget,max_eq_right C.upper_pos,max_eq_right C.lower_pos,max_eq_right hn,
    ← Nat.add_mul,← Nat.mul_add,Nat.add_comm C.upper.dimension,C.sum_eq]

def join (h : N.Bounds s) (U : Plan M k s b (x.quotient C)) (L : Next x C M k s b) :
    Plan M k s b x where
  tree := .charge (node N s) (U.tree.bind (follow x C L))
  correct f hf := by
    simp only [Query.requests,Query.requests_bind] at hf
    simp only [Query.run,Query.run_bind]
    exact follow_exact x C L _ f (U.correct f fun q hq => hf q (List.mem_append_left _ hq))
      (fun q hq => hf q (List.mem_append_right _ hq))
  mass f := by
    rw [Query.requests,Query.requests_bind,spent_append]
    exact (Nat.add_le_add (U.mass f) (follow_mass x C L _ f)).trans_eq
      ((Nat.add_comm _ _).trans C.sum_eq)
  work f := by
    rw [Query.localCost,Query.localCost_bind,← budget_sum C]
    have hu := U.work f
    have hl := follow_work x C L (U.tree.run f) f
    have hn := node_le (b := b) h
    omega

end GI.Vector.Affine.Large.Plan
