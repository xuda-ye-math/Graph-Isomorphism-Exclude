module

public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Cluster
public import GITheory.Auxiliary.SingleExponential.Components.Movement

@[expose] public section

/-!
# The two charges of a shared endpoint

Distinct vertices consume distinct factors of the coefficient algebra.
Distinct rectangles consume disjoint parts of the charged module. The
ratio between these two orbit sizes is the local incidence count.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Covering Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {V : Submodule F W}
    {x y : W} {d : Hand} {o : Orbit P R} {a : o.Index} {D : Deck G}

section

omit [DecidableEq W]

theorem corner_charge (P : Family F G W) (i : P.Center) :
    (P.labels.stabilizer i).index * finrank F (Corner i) ≤ finrank F P.coeff := by
  classical
  let := Fintype.ofFinite P.Center
  let s := orbit P.labels i ⊤
  have e : (P.labels.stabilizer i).index = s.toFinset.card := by
    rw [← Subgroup.relIndex_top_right,← orbit_size,Set.ncard_eq_toFinset_card']
  have t (j : P.Center) (hj : j ∈ s.toFinset) :
      finrank F (Corner j) = finrank F (Corner i) := by
    obtain ⟨g,_,hg⟩ := Set.mem_toFinset.mp hj
    exact (P.motion.pull hg).toLinearEquiv.finrank_eq
  have u := (cornerEquiv F (A := P.coeff)).toLinearEquiv.finrank_eq
  rw [finrank_pi_fintype] at u
  rw [u,e,← smul_eq_mul,← Finset.sum_const,← Finset.sum_congr rfl t]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)

end

def stabilizer (d : Hand) (o : Orbit P R) (a : o.Index) :=
  (vertex P R d).labels.stabilizer (parent d o a)

theorem inside (d : Hand) (o : Orbit P R) (a : o.Index) :
    o.K a ≤ stabilizer d o a :=
  fun g hg => (parent_move d o a g).symm.trans (congrArg (parent d o) hg)

theorem charge (d : Hand) (o : Orbit P R) (a : o.Index) :
    (stabilizer d o a).index * finrank F (Corner (parent d o a)) ≤
      finrank F (vertex P R d).coeff :=
  corner_charge _ _

theorem incidence (d : Hand) (o : Orbit P R) (a : o.Index) :
    (o.K a).relIndex (stabilizer d o a) * (stabilizer d o a).index = o.count := by
  rw [Subgroup.relIndex_mul_index (inside d o a),o.index]

end GI.Auxiliary.SingleExponential.Components.Aggregate
