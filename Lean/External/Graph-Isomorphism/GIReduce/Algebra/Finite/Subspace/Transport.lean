module

public import GIReduce.Algebra.Finite.Subspace.Split
public import GIReduce.Algebra.Finite.Scalar.Service

@[expose] public section

/-!
# Solvable subspace transport

The recursion returns the full coset, including the kernel of the module
action. Its leaf count includes all auxiliary affine recursions. Local
work at a node, including the decomposition selector and terminal field
algorithms, is separate from this count.
-/

namespace GI.FiniteAlgebra.Dispatch.Rows

open Transport

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] {N : Frame.{u,v} p P}
    (x : Rows N)

def zero {a : ℕ} (hn : N.dimension = 0) : Result x.solutions a 1 := by
  have : Subsingleton N.V := not_nontrivial_iff_subsingleton.mp
    (fun h => hn.not_gt (N.dimension_pos_iff.mpr h))
  apply Result.leaf (some ⟨N.gens,1⟩)
  ext g
  change g * (1 : N.G)⁻¹ ∈ listGroup N.gens ↔ N.action.subspaces.act x.A g = x.B
  rw [N.generated]
  refine iff_of_true (Subgroup.mem_top _) ?_
  ext v
  rw [Subsingleton.elim v 0]
  exact iff_of_true (Submodule.zero_mem _) (Submodule.zero_mem _)

variable [DecidableEq P]

def scalar {a : ℕ} (h : N.action.Scalar) : Result x.solutions a 1 :=
  Result.leaf _ (N.action.scalarTransport_exact N.π N.points N.gens N.generated N.coords
    x.rs x.ts p N.faithful N.full (Nat.card_zmod p))

def engine (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] [DecidableEq P]
    (σ : Selector.{u,v} p P) (D : ℕ) : Engine.{u,v} p P D (extraCost D) where
  Job := Rows
  hits _ x := x.solutions
  closed _ x := x.closed
  branch _ x := x.restrict
  branch_exact _ x := x.restrict_exact
  zero _ x := x.zero
  scalar _ x := x.scalar
  split _ x hD C := x.split C σ hD

def solve (σ : Selector.{u,v} p P) :
    Result x.solutions (extraCost N.dimension) ((N.dimension+1)^30) :=
  (engine p P σ N.dimension).solve σ N x le_rfl

theorem solve_work (σ : Selector.{u,v} p P) :
    (x.solve σ).work ≤ (N.dimension+1)^30 * ((N.dimension^2+1)^30+1) :=
  (Nat.le_add_right _ _).trans (x.solve σ).bound

noncomputable def structuralAnswer :
    Result x.solutions (extraCost N.dimension) ((N.dimension+1)^30) :=
  x.solve (structural p P)

theorem structural_exact :
    answers x.structuralAnswer.answer = {g | N.action.subspaces.act x.A g = x.B} :=
  x.structuralAnswer.correct

end GI.FiniteAlgebra.Dispatch.Rows
