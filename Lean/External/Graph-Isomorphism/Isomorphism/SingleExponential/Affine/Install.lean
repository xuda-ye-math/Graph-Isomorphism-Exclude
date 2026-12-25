module

public import Isomorphism.SingleExponential.Affine.Principal.Install
public import Isomorphism.SingleExponential.Affine.Principal.Access
public import Isomorphism.SingleExponential.Affine.Seed.Result
public import Isomorphism.SingleExponential.Projection.Install

@[expose] public section

/-!
# Uniform affine descent from the shared span service

Both kinds of irreducible affine jobs now use the same span solver.
The principal comparison uses the retained letter action on operators.
The nonprincipal comparison uses the natural chart on a component line.
Both run through the bounded descent and the cyclic projection wrapper.
-/

noncomputable section

namespace GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine

open GI.Vector.Affine GI.RAM.First.Quartic.Inflation.Affine
open GI.RAM.First.Quartic.Inflation.Affine.Descent
open GI.Quartic.Inflation (engine)
open GI.RAM.QuarticProjection.Inflation.Affine (automorphism)

variable (main : GI.CFSG.Factors) (i : ℕ) (aux : Seed.Solver)

def procedures :=
  policy (linear main i (GI.Vector.Affine.Frame.LetterCover.viaAuxiliary aux))
    (Nonprincipal.Semantic.singleExponential aux i engine (automorphism main))

def solver (k : ℕ) (ha : Seed.Physical aux) :
    SingleExponentialSolver k i (procedures main i aux) :=
  assembledSingleExponential _ _ k
    (linear_runs main i _ (Merged.via_auxiliary aux ha))
    (Seed.singleExponentialConcrete aux ha (automorphism main) i)

end GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine

namespace GI.SingleExponential

open GI.Faithful GI.Faithful.Ordinary GI.Quartic.Large
open GI.RAM.Auxiliary.SingleExponential (Solver Physical)
open GI.RAM.QuarticProjection.SingleExponential.Inflation.Affine (procedures solver)

theorem of_ordinary_auxiliary {k : ℕ} {c : Rules} (main : GI.CFSG.Factors)
    (aux : Solver) (physical : Physical aux)
    (hk : 42 ≤ k) (A : Solvers c) (Q : Entry.Replay k A)
    (ha : ∀ d hd, (A d hd).Correct) (work : ∀ d hd, Exact.Priced (A d hd)) :
    UniformSingleExponentialGI :=
  of_ordinary_affine main (fun d => (procedures main c.index aux d).solver)
    (solver main c.index aux (k+6) physical) hk A Q ha work

end GI.SingleExponential
