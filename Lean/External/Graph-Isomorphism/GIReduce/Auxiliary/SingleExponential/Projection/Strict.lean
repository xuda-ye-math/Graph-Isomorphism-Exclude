module

public import GITheory.Auxiliary.SingleExponential.Projection.Cyclic
public import GITheory.Auxiliary.SingleExponential.Projection.Scalar
public import GIReduce.Auxiliary.SingleExponential.Projection.Cut
public import GIReduce.Auxiliary.Common.Transfer

@[expose] public section

/-!
# Strict common-algebra descent for a normalized pair

Test the left cyclic space on the smaller mask. If it fills the
ambient space, the right cyclic space on the larger mask is proper.
Only the selected split needs the projection algorithm.
-/

noncomputable section

namespace GI.Auxiliary.SingleExponential.Model

open GI.FiniteAlgebra GI.Position.Batches GI.Auxiliary.Projection
open Module MulOpposite
open Recursion

variable {F V A B : Type*} [Field F] [AddCommGroup V] [Module F V]
    [Ring A] [Algebra F A] [Module Aᵐᵒᵖ V] [IsScalarTower F Aᵐᵒᵖ V]
    [Ring B] [Algebra F B] [Module Bᵐᵒᵖ V] [IsScalarTower F Bᵐᵒᵖ V]
    {K I : Type} [Group K] [Fintype I] [DecidableEq I] {s : ℕ}
    {P : Pair F K V A B} {p : Parts K s I} {d e : Finset I}

namespace Cut

variable (c : Cut P p d) (x : V)

abbrev firstSpace := space (generated c.left.operators ⊤) x
abbrev secondSpace := space (generated c.right.operators ⊤) x

def Strict := c.firstSpace x ≠ ⊤ ∨ c.secondSpace x ≠ ⊤

theorem excludes [Finite K] (b : Cut P p e)
    (de : d ⊆ e) (T : Finset I) (hd : Disjoint T d) (he : Disjoint T eᶜ)
    (ht : ¬ p.block T ≤ scalars P.D.action) (h : c.firstSpace x = ⊤) :
    b.secondSpace x ≠ ⊤ := by
  intro k
  have dj : Disjoint d eᶜ := Disjoint.mono_left de disjoint_compl_right
  have cross := joint P c.L b.R (p.lifts_commute P.D.action dj)
  have hT := (p.block_series T).perfect
  apply ht
  apply perfect_scalar
  intro g z u
  have hg := centralizes P.D c.L (g := g.val) (p.lifts_commute P.D.action hd g)
  have hz := centralizes P.other b.R (g := z.val) (p.lifts_commute P.D.action he z)
  have hmem := belongs h k (cross.both ⊤ ⊤) hz
  exact congrArg (fun a : RowEnd F V => a.unop u) (hg _ hmem)

variable {x} [Finite (RowEnd F V)] {n : ℕ} {y : V}
    {l : List c.L.group} {r : List c.R.group}

theorem strict_space (hs : c.Strict x) (t : Projection.Common c.left c.right x y l r n) :
    t.data.U ≠ ⊤ := by
  intro he
  rcases hs with h|h
  · apply h
    exact top_unique (he.ge.trans (include_space (generated_le
      (fun _ hu => mem_generated hu (fun _ _ => Submodule.mem_top))) x))
  · apply h
    rw [show t.data.U = space t.stage.E x from t.data.equal] at he
    exact top_unique (he.ge.trans (include_space (generated_le
      (fun _ hu => mem_generated hu (fun _ _ => Submodule.mem_top))) x))

theorem strict_dimension [DecidableEq F] (hs : c.Strict x)
    (t : Projection.Common c.left c.right x y l r n) {m : ℕ}
    (b : Basis (Fin n) F V) (a : Basis (Fin m) F c.left.coeff) :
    (t.basis b a).1 < n := by
  let := Module.Finite.of_basis b
  have dim := Submodule.finrank_lt_finrank_of_lt (lt_top_iff_ne_top.mpr (c.strict_space hs t))
  rw [finrank_top,finrank_eq_card_basis b,Fintype.card_fin,
    ← (t.data.coordinates (t.records.left.algebra b a).2 b).finrank_eq,
    finrank_eq_card_basis (t.basis b a).2,Fintype.card_fin] at dim
  exact dim

end Cut

variable [Finite K] {k : ℕ} (p : Parts K s (Fin k)) (i : Fin k)
    (small : ∀ j, 12 * p.n j ≤ s)
    (active : ¬ p.block {i} ≤ scalars P.D.action)
    (inner : Cut P p (p.inner i small)) (outer : Cut P p (p.outer i small)) (x : V)

include active in
theorem strict_outer (h : inner.firstSpace x = ⊤) : outer.Strict x := by
  right
  refine inner.excludes x outer (Finset.subset_insert _ _) {i} ?_ ?_ active h
  · exact Finset.disjoint_singleton_left.mpr (Parts.omitted i _)
  exact Finset.disjoint_singleton_left.mpr (by simp [Parts.outer])

end GI.Auxiliary.SingleExponential.Model
