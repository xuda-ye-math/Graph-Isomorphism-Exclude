module

public import GITheory.Auxiliary.SingleExponential.Components.Aggregate.Kernel
public import GITheory.Auxiliary.SingleExponential.Components.Individual
public import GIReduce.Auxiliary.SingleExponential.Components.Covering.Rows
public import GIReduce.Auxiliary.SingleExponential.Components.Ideals.Build

@[expose] public section

/-!
# One aggregate for each index of the cover

A cluster uses an orbit of nonzero rectangles and a common endpoint.
The width hypothesis is strict, so the aggregate still admits a
nonzero annihilator.
-/

noncomputable section
set_option autoImplicit false

namespace GI.Auxiliary.SingleExponential.Components.Aggregate

open GI.Auxiliary.Residue Ideals Covering Module

variable {F G W : Type} [Field F] [Group G] [Ring W] [Algebra F W]
    [Finite W] [DecidableEq W] {P R : Family F G W} {V : Submodule F W}
    {x y : W} {d : Hand} {o : Orbit P R} {a : o.Index} {D : Deck G}

def parent (d : Hand) (o : Orbit P R) (a : o.Index) := label P R d (o.addr a)

theorem parent_move (d : Hand) (o : Orbit P R) (a : o.Index) (g : G) :
    parent d o (o.action.act a g) = (vertex P R d).labels.act (parent d o a) g := by
  rw [parent,← o.carries]
  exact equivariant d P R _ _

structure Cluster (V : Submodule F W) (x y : W) (d : Hand) (o : Orbit P R)
    (a : o.Index) (D : Deck G) : Prop where
  invariant : Invariant P R V
  source : x ∈ V
  target : y ∈ V
  live : ∀ i, o.value x i ≠ 0
  inside : D.J ≤ (vertex P R d).labels.stabilizer (parent d o a)
  thin : (o.K a).relIndex D.J * finrank F (piece P R V (o.addr a)) <
    finrank F (Corner (parent d o a))

def center (d : Hand) (o : Orbit P R) (a : o.Index) (D : Deck G) :=
  D.origin (vertex P R d).labels (parent d o a)

def batch (o : Orbit P R) (a : o.Index) (D : Deck G) (i : D.Index) :=
  o.addr ∘ (D.rows o.action a i).get

theorem batch_injective (o : Orbit P R) (a : o.Index) (D : Deck G) (i : D.Index) :
    Function.Injective (batch o a D i) :=
  o.list.injective.comp (List.nodup_iff_injective_get.mp (D.nodup _ _ _))

theorem each (o : Orbit P R) (a : o.Index) (D : Deck G) (i : D.Index) :
    Nonempty (Fin (D.rows o.action a i).length) := by
  have t : o.action.act a (D.rep i) ∈ D.rows o.action a i := by
    rw [D.rows_eq,List.mem_map]
    exact ⟨a,(D.base _ _ _).mpr ⟨1,D.J.one_mem,o.action.act_one a⟩,rfl⟩
  obtain ⟨j,_⟩ := List.get_of_mem t
  exact ⟨j⟩

namespace Cluster

variable (u : Cluster V x y d o a D)
include u

theorem moves (i : D.Index) (g : G) :
    center d o a D (D.action.act i g) =
      (vertex P R d).labels.act (center d o a D i) g :=
  D.origin_move _ _ u.inside i g

theorem assigns (i : D.Index) (j : Fin (D.rows o.action a i).length) :
    label P R d (batch o a D i j) = center d o a D i :=
  D.row_origin _ _ _ (parent d o) (parent_move d o) u.inside i (List.get_mem _ j)

theorem bound (i : D.Index) :
    ∑ j, finrank F (piece P R V (batch o a D i j)) < finrank F (Corner (center d o a D i)) := by
  have eq (j : Fin (D.rows o.action a i).length) :
      finrank F (piece P R V (batch o a D i j)) = finrank F (piece P R V (o.addr a)) := by
    obtain ⟨g,e⟩ := o.trans a ((D.rows o.action a i).get j)
    exact (u.invariant.rank_eq ((o.carries _ g).trans (congrArg o.addr e))).symm
  have ht := ((vertex P R d).motion.pull (i := parent d o a) (g := D.rep i) rfl).toLinearEquiv.finrank_eq
  simp only [eq,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,D.length]
  exact u.thin.trans_eq ht.symm

end Cluster

end GI.Auxiliary.SingleExponential.Components.Aggregate
