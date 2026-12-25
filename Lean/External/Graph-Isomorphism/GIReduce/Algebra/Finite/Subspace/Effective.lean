module

public import GIReduce.Algebra.Finite.Subspace.Linear
public import GIReduce.Algebra.Finite.Subspace.Coordinates
public import GIReduce.Algebra.Finite.Selection.Run

@[expose] public section

/-!
# Solvable linear service from a prime-field coordinate system

The supplied basis of each question is read by projection. All
decomposition steps, including the commuting case, now use the
generator algorithms. No selector or transport oracle is required.
The terminal call count is separate from the local costs.
-/

namespace GI.FiniteAlgebra.Transport.LinearQuestion

open Module Dispatch

universe u v w
variable {F : Type*} {H : Type u} {V : Type v} {P : Type w}
  [Field F] [Finite F] [Group H] [AddCommGroup V] [Module F V] [Fintype P]
  [DecidableEq H] [DecidableEq P] (q : LinearQuestion F H V P)
  {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) F] (d : Coordinates (ZMod p) F)

def effective : q.Reply :=
  q.solve d (Coordinates.readBasis q.basis) (Dispatch.effective p P)

def leaves : ℕ :=
  ((q.task d (Coordinates.readBasis q.basis)).solve (Dispatch.effective p P)).work

theorem effective_exact :
    answers (q.effective d).answer =
      {g | (rowSpan F q.source).map (q.action.act g) = rowSpan F q.target} :=
  (q.effective d).correct

theorem effective_short {b : GeneratorCoset H} (hb : (q.effective d).answer = some b) :
    b.generators.length ≤ Nat.card P * Nat.card P := (q.effective d).short _ hb

theorem leaves_bound :
    let n := finrank (ZMod p) F * q.dimension
    q.leaves d ≤ (n+1)^30 * ((n^2+1)^30+1) :=
  q.solve_work d (Coordinates.readBasis q.basis) (Dispatch.effective p P)

variable {e : ℕ} (b : Basis (Fin e) (ZMod p) F)

def fromFieldBasis : q.Reply := q.effective (Coordinates.readBasis b)

theorem basis_bound :
    let n := e * q.dimension
    q.leaves (Coordinates.readBasis b) ≤ (n+1)^30 * ((n^2+1)^30+1) := by
  simpa only [finrank_eq_card_basis b,Fintype.card_fin] using
    q.leaves_bound (Coordinates.readBasis b)

end GI.FiniteAlgebra.Transport.LinearQuestion
