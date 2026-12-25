module

public import GIReduce.Auxiliary.Residue.Labels
public import GIReduce.Auxiliary.Residue.Access
public import GITheory.Auxiliary.Residue.Color

@[expose] public section

/-!
# A rank computation and the complete family of color tests

The row spaces are lists of primitive labels from the computed
enumeration. Their images are tested simultaneously, with one call
to the ordinary solver only when some generator fails.
-/

noncomputable section

namespace GI.Auxiliary.Residue

open Module GI.FiniteAlgebra TensorProduct
open scoped Pointwise

variable {F D : Type*} [Field F] [AddCommGroup D] [Module F D]
open GI.Position.Batches GI.Auxiliary.Common GI.FiniteAlgebra.Transport
variable {G : Type*} [Group G]
variable {A : Type*} [Ring A] [Algebra F A]
variable {B : Type*} [Ring B] [Algebra F B]
variable {W X : Type*} [AddCommGroup W] [Module F W] [AddCommGroup X] [Module F X]

namespace Color

variable [DecidableEq F] {n : ℕ} (b : Basis (Fin n) F W) (u : End F W)

omit [DecidableEq F] in
theorem values : rowSpan F (((List.finRange n).map b).map u) = u.range := by
  rw [Coordinates.rowSpan_image,rowSpan_basis,Submodule.map_top]

def rank := (explicitBasis b u.range _ (values b u)).1

theorem correct : rank b u = weight u := by
  let e := explicitBasis b u.range _ (values b u)
  change e.1 = finrank F u.range
  rw [finrank_eq_card_basis e.2,Fintype.card_fin]

theorem rank_le : rank b u ≤ n := explicitBasis_length _ _ _ _

variable {l : ℕ} (v : Center.Enumeration A l)

def rows (c : Label A → ℕ) (i : ℕ) :=
  (v.values.filter fun e => decide (c e = i)).map Subtype.val

theorem row_limit (c : Label A → ℕ) (i : ℕ) : (rows v c i).length ≤ l := by
  rw [rows,List.length_map]
  exact (List.length_filter_le _ _).trans v.size

omit [DecidableEq F] in
theorem span (c : Label A → ℕ) (i : ℕ) :
    rowSpan F (rows v c i) = space F c i := by
  unfold rowSpan space
  congr 1
  ext x
  simp only [Set.mem_ofPred,rows,List.mem_map,List.mem_filter,v.full,true_and,decide_eq_true_eq]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

variable [Finite F] {s k p t r : ℕ} [Fact p.Prime] [Algebra (ZMod p) F]
  (L : Access G s) (d : Basis (Fin k) (ZMod p) F) (a : Basis (Fin t) F A)
  {ρ : LinearRight F G A} (h : Permutes ρ) (f g : Label A → ℕ)

def compare (hf : ∀ e, f e < r) : Test (fun y => ∀ e, f e = g (h.move y e)) s := by
  let xs := fun i : Fin r => rows v f i.val
  let ys := fun i : Fin r => rows v g i.val
  have he (y : G) : Rows.works ρ xs ys y ↔ ∀ e, f e = g (h.move y e) := by
    simp only [Rows.works,xs,ys,span]
    exact h.criterion f g hf y
  exact match L.test d a ρ xs ys with
  | .full hh => .full fun y => (he y).mp (hh y)
  | .proper z => .proper (z.weaken fun y => (he y).mpr)

end Color

end GI.Auxiliary.Residue
