module

public import GIReduce.Bound.SingleExponential.Ordinary.Installed

@[expose] public section

/-!
# One chart policy for all three ordinary services

The principal service runs the shorter chart under an enlarged structural
allowance. The nonprincipal service uses the supplied auxiliary solver on
the natural letter action and the bounded list on a small factor. Both
choices are fixed before the program receives any reply. At index zero
the local affine alternative uses only a two-point orbit.
-/

noncomputable section

namespace GI.SingleExponential.Frames

open GI.Faithful GI.Faithful.Ordinary GI.Faithful.Ordinary.Frame
open GI.Faithful.Ordinary.Frame.Enumeration
open GI.Vector.Affine.Job.Seed

abbrev SpanSolver := ∀ p [Fact p.Prime], GI.Auxiliary.Solver.{0,0} (ZMod p)

variable (main : GI.CFSG.Factors) (aux : SpanSolver)

def charts (d : ℕ) : Charts d := ⟨_,main.aut,aux⟩

variable {d p : ℕ} [Fact p.Prime] {P : Type} [Fintype P] [DecidableEq P]
    {M : GI.Vector.Affine.Frame.{0,0} p P d} {x : GI.Vector.Affine.Job M}

theorem chart_input (w : x.Seed) (hs : M.action.Simple)
    (hn : ¬ GI.Vector.Affine.Principal M.action x.f) :
    letI := (charts main aux d).policy
    w.selectedTable hs hn =
      (w.singleExponentialService (w.label 1) aux main.aut hs hn).ordinaryTable := rfl

variable {β : ℕ} [Cells β] (base : Raised.Plan) (op : ℕ) (hd : 5 ≤ d)

abbrev chartRules : Rules :=
  letI := structuralCells (β := β)
  publicRules base 0 op

abbrev continuation :
    letI := structuralCells (β := β)
    Continuation (plan base 0 op).rules.aggregate d hd :=
  letI := structuralCells (β := β)
  letI := (charts main aux d).policy
  let S := core base 0 op main hd
  let h := bounds base 0 op
  resume S h (Core.top S) (Core.dispatch S h (frameActions base 0 op main hd))

def installed : Ordinary.Exact.Solver (chartRules base op) d :=
  solver (continuation main aux base op hd)

theorem installed_correct : (installed main aux base op hd).Correct :=
  letI := structuralCells (β := β)
  letI := (charts main aux d).policy
  ordinary_correct base 0 op main hd

theorem installed_priced :
    GI.SingleExponential.Exact.Priced (installed main aux base op hd) :=
  letI := structuralCells (β := β)
  letI := (charts main aux d).policy
  ordinary_priced base 0 op main hd

end GI.SingleExponential.Frames
