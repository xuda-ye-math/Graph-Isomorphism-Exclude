module

public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Hierarchy
public import GIReduce.Auxiliary.SingleExponential.Components.Aggregate.Leaves

@[expose] public section

/-!
# Charging a concrete family of shared endpoint constraints

Large rectangles pay directly for their own endpoints. In the other
case the cover from the ordered generators yields a cluster, with
total corner dimension at most a single exponential times the
larger of the two original charges.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Covering Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {V : Submodule F W}
    {x y : W} {d : Hand} {o : Orbit P R} {a : o.Index} {D : Deck G}

variable (d : Hand) (o : Orbit P R) (a : o.Index) (l : List G) (hl : listGroup l = ⊤)

abbrev rank (V : Submodule F W) := finrank F (o.space V a)
abbrev cost := finrank F (Corner (parent d o a))

variable [Finite G] {s : ℕ} (π : G →* Equiv.Perm (Fin s)) (hi : Function.Injective π)

def deck (V : Submodule F W) :=
  (hierarchy d o a l hl).select π hi (rank o a V) (cost d o a)

variable [Module.Finite F W] (h : Invariant P R V) (hx : x ∈ V) (hy : y ∈ V)
    {m : ℕ} (hv : finrank F V ≤ m) (hc : finrank F (vertex P R d).coeff ≤ m)

omit [Finite G] in
include h hv in
theorem direct (e : cost d o a ≤ rank o a V) : o.count * cost d o a ≤ m :=
  (Nat.mul_le_mul_left _ e).trans ((o.rank h a).trans hv)

include h hv hc in
theorem total_charge : (deck d o a l hl π hi V).size * cost d o a ≤ 2^(3*s+1)*m := by
  apply Hierarchy.charge
  · exact (charge d o a).trans hc
  · change (o.K a).index * rank o a V ≤ m
    rw [o.index]
    exact (o.rank h a).trans hv

omit [Module.Finite F W] in
include h hx hy in
theorem cluster (u : Individual P R x y) (nz : o.value x a ≠ 0)
    (e : rank o a V < cost d o a) :
    Cluster V x y d o a (deck d o a l hl π hi V) := by
  refine ⟨h,hx,hy,?_,Hierarchy.parent _ _ _ _ _,Hierarchy.narrow _ _ _ _ _ e⟩
  intro i t
  obtain ⟨g,hg⟩ := o.trans a i
  apply nz
  apply (u.invariant (o.addr a) g).mpr
  rw [o.carries,hg]
  exact t

end GI.Auxiliary.SingleExponential.Components.Aggregate
