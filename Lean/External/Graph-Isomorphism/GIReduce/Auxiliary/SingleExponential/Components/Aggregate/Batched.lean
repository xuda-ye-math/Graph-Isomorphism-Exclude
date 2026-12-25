module

public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Direct

@[expose] public section

/-!
# Prescriptions at the selected cover indices

Every occurrence of a parent carries the same physical map, even
when two occurrences have different incidence lists. For pricing,
transport the dimension of the original corner to the first index.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Covering Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {V : Submodule F W}
    {x y : W} {d : Hand} {o : Orbit P R} {a : o.Index} {D : Deck G}

open GI.Position.Batches

namespace Cluster

variable (u : Cluster V x y d o a D)

variable [Finite G] [Module.Finite F W] [DecidableEq F] [IsSemisimpleRing (vertex P R d).coeff]
    (b : ∀ i : (vertex P R d).Center, IndexedBasis F (Corner i))
    (h : u.pattern.colors = Set.univ)

def demand : Demand P R x y d where
  n := D.size
  pos := D.index.symm ▸ Subgroup.index_pos
  action := D.action
  trans := D.trans
  c := center d o a D
  rules := u.leaves b h
  source := u.retains_source b h
  target := u.retains_target b h

theorem size : (u.demand b h).size = cost d o a :=
  ((vertex P R d).motion.pull (i := parent d o a)
    (g := D.rep (u.demand b h).first) rfl).toLinearEquiv.finrank_eq

theorem paid {m s : ℕ} (hc : finrank F (vertex P R d).coeff ≤ m)
    (ht : D.size * cost d o a ≤ 2^(3*s+1)*m) : (u.demand b h).Paid s m := by
  have e : 0 < (stabilizer d o a).index := Subgroup.index_pos
  apply Demand.Paid.of_linear
  · rw [u.size b h]
    exact (Nat.le_mul_of_pos_left _ e).trans ((charge d o a).trans hc)
  · rw [u.size b h]
    exact ht

end Cluster

end GI.Auxiliary.SingleExponential.Components.Aggregate
