module

public import GIReduce.Auxiliary.Common.Finish
public import GITheory.Auxiliary.Common.Quotient

@[expose] public section

/-!
# Descent for a necessary condition in a quotient

All input subspaces are presented by rows. The output is either
a rejection, a proper one-sided test on the original vector space,
or a balanced record on a strictly smaller algebra.
-/

noncomputable section

namespace GI.Auxiliary.Common

open Module MulOpposite GI.Position.Batches GI.FiniteAlgebra GI.Auxiliary.Projection

variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
variable {M : Type*} [Ring M] [Algebra F M]

namespace Window

variable {W : Type*} [Ring W] [Algebra F W] {C : Subalgebra F M}
    (π : C →ₐ[F] W) (L N : Submodule F W)

variable [DecidableEq F] {t : ℕ} (b : Basis (Fin t) F M)
    (r : Rows C t) (c : Coordinates F W) (ls : List W)

def preRows :=
  let a := (basis b r).2
  (Fiber.rows (Coordinates.fromBasis a) c π.toLinearMap ls).map C.val.toLinearMap

theorem pre_span :
    rowSpan F (preRows π b r c ls) = preimage π (rowSpan F ls) := by
  rw [preRows,row_span_map,Fiber.span]
  rfl

theorem pre_length : (preRows π b r c ls).length ≤ t := by
  rw [preRows,List.length_map,Fiber.length]
  simp only [Coordinates.fromBasis,List.length_map,List.length_finRange]
  exact explicitBasis_length b _ _ r.span

end Window

namespace Regular

variable {G : Type*} [Group G] (A : Side F G V)
variable {H : Type*} [Group H] (B : Side F H V)
variable {R : Regular F V M} {A B} {n t : ℕ} {f : R.Endpoint A n t}
  {g : R.flip.Endpoint B n t} {T : Set (G × H)} [Finite M]
  {C : Subalgebra F M} {W : Type*} [Ring W] [Algebra F W]

namespace Record

open Window

variable (z : Record f g T C) (π : C →ₐ[F] W)

def Necessary (L N : Submodule F W) : Prop :=
  ∀ i j p q, R.Label A i p → R.flip.Label B j (turn q) → ∀ hp : p.val ∈ C,
    q.val ∈ C → q*p = z.target →
    move L (residue π (restrictUnit C p hp)) = N

theorem forced {L N : Submodule F W} (hf : z.Necessary π L N) :
    R.Forces A B C z.target (preimage π L) (preimage π N) := by
  intro i j p q hi hj hp hq he
  exact pull_move π L N (restrictUnit C p hp) (hf i j p q hi hj hp hq he)

variable [Finite (RowEnd F V)] [DecidableEq F]
variable {p k : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Basis (Fin k) (ZMod p) F)

def descend (hs : Function.Surjective π) (c : Coordinates F W) (ls ns : List W)
    (h : ∃ x ∈ rowSpan F ls, ∃ y : W, x*y ∉ rowSpan F ls)
    (hf : z.Necessary π (rowSpan F ls) (rowSpan F ns)) : Restart f g T C := by
  apply Descent.finish d
  apply z.shrink d (preRows π f.common z.rows c ls) (preRows π f.common z.rows c ns)
  · rw [pre_span,pre_span]
    exact z.forced π hf
  · rw [pre_span]
    exact noninvariant π _ hs h

end Record

end Regular

end GI.Auxiliary.Common
