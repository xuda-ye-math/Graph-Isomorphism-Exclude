module

public import GIReduce.Algebra.Finite.Affine.Split
public import GIReduce.Algebra.Finite.Affine.Service
public import GIReduce.Algebra.Finite.Transport.Recursion

@[expose] public section

/-!
# Solvable affine transport

All terminal calls are direct generator algorithms. Decomposition choices
are explicit arguments. The structural selector gives an unconditional
mathematical solution and leaf count, without an implementation claim for
that selector.
-/

namespace GI.FiniteAlgebra.Dispatch.Affine

open Transport

universe u v w

variable {p : ℕ} [Fact p.Prime] {P : Type w} [Fintype P] {N : Frame.{u,v} p P}
    (x : Affine N)

def zero (hn : N.dimension = 0) : Result x.solutions 0 1 := by
  have : Subsingleton N.V := not_nontrivial_iff_subsingleton.mp
    (fun h => hn.not_gt (N.dimension_pos_iff.mpr h))
  apply Result.leaf (some ⟨N.gens,1⟩)
  ext g
  change g * (1 : N.G)⁻¹ ∈ listGroup N.gens ↔ x.f g = x.target
  rw [N.generated]
  exact iff_of_true (Subgroup.mem_top _) (Subsingleton.elim _ _)

variable [DecidableEq P]

def scalar (h : N.action.Scalar) : Result x.solutions 0 1 :=
  Result.leaf _ (N.action.scalarFiber_exact N.π N.points N.gens N.generated N.coords
    N.faithful N.full x.f x.cocycle x.target)

def engine (p : ℕ) [Fact p.Prime] (P : Type w) [Fintype P] [DecidableEq P] (D : ℕ) :
    Engine.{u,v} p P D 0 where
  Job := Affine
  hits _ x := x.solutions
  closed _ x := x.closed
  branch _ x := x.restrict
  branch_exact _ x := x.restrict_exact
  zero _ x := x.zero
  scalar _ x := x.scalar
  split _ x _ := x.split

def solve (σ : Selector.{u,v} p P) : Result x.solutions 0 ((N.dimension+1)^30) :=
  (engine p P N.dimension).solve σ N x le_rfl

theorem solve_work (σ : Selector.{u,v} p P) : (x.solve σ).work ≤ (N.dimension+1)^30 := by
  simpa using (x.solve σ).bound

noncomputable def structuralAnswer : Result x.solutions 0 ((N.dimension+1)^30) :=
  x.solve (structural p P)

theorem structural_exact : answers x.structuralAnswer.answer = {g | x.f g = x.target} :=
  x.structuralAnswer.correct

end GI.FiniteAlgebra.Dispatch.Affine
