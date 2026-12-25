module

public import Isomorphism.SingleExponential.Install
public import Isomorphism.SingleExponential.Tables.Caller
public import Isomorphism.SingleExponential.Projection.Top
public import Isomorphism.SingleExponential.Projection.Chief.Program
public import Isomorphism.SingleExponential.Projection.Affine.Vector

@[expose] public section

/-!
# Graph assembly from an ordinary replay and a bounded affine solver

The graph table, projection, perfect-layer recognition, diagonal
tests and first-stage faithful recursion are installed here. The
elementary call uses a fixed register offset of six to protect the
suspended input, the plan, the equalizer state and the response.
-/

noncomputable section
namespace GI.SingleExponential

open GI.Faithful GI.Faithful.Ordinary GI.Quartic.Large
open GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine (vector Solver)
open GI.RAM.QuarticProjection.SingleExponential.Chief (program)

variable {k : ℕ} {c : Rules} (main : GI.CFSG.Factors)
    (D : ∀ d, Inflated.AffineSolver d c.index) (M : Solver (k+6) c.index D)

def installed : TopProgram k (c := c)
    (fun d hd => Inflation.projection main hd (D d) 0) :=
  GI.RAM.QuarticProjection.SingleExponential.top
    (GI.RAM.QuarticProjection.SingleExponential.Inflation.Linear.vector (vector D M))
    (program main _ _ 0)

include main M in
theorem of_ordinary_affine (hk : 42 ≤ k) (A : Solvers c) (Q : Entry.Replay k A)
    (ha : ∀ d hd, (A d hd).Correct) (work : ∀ d hd, Exact.Priced (A d hd)) :
    UniformSingleExponentialGI :=
  of_implementations Table.prices (Table.reduction_correct main)
    (Table.reduction_metered main) (Table.caller hk main)
    A Q (Inflation.price c.index 0) (fun d hd => Inflation.projection main hd (D d) 0)
    ha (fun d hd => Inflation.projection_correct main hd (D d) 0)
    (installed main D M) work (fun d hd => Inflation.projection_priced main hd (D d) 0)

end GI.SingleExponential
