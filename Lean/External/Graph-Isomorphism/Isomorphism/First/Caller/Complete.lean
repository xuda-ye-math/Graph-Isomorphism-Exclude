module

public import Isomorphism.First.Caller.Header
public import Isomorphism.First.Caller.Projected
public import Isomorphism.First.Caller.Assembly
public import GIMachine.First.Return.Actual

@[expose] public section

/-!
# A table kernel suffices at the rooted graph port

The kernel receives an ordinary encoded table and returns only the
first projections of the listed generators. All paired input, header
retention, lifting, call-site relocation and output logic is fixed.
-/

noncomputable section

namespace GI.Graph.FirstPlans.Frame.Kernel

open GI.RAM GI.RAM.First GI.Tables GI.GraphCost GI.Graph.FirstPlans.Alternative

variable {deg k : ℕ} {r : Rates} {T : ∀ d, 5 ≤ d → Reduction r d}

def table (K : Kernel deg k T) (ht : ∀ d hd, (T d hd).Correct) :
    TableCaller (outer deg) (Direct.inner k) T :=
  ProjectedCaller.restore (bank deg) Lift.solver ht K.project

def complete (K : Kernel deg k T) (ht : ∀ d hd, (T d hd).Correct) :
    Caller (outer deg) (Direct.inner k) T :=
  TableCaller.prepend (bank deg) (K.table ht)

def wrap (deg : ℕ) (core : Block) : Block :=
  .seq (retain core) (.basic (Return.finalProgram 0 (30+deg)))

theorem complete_code (K : Kernel deg k T) (ht : ∀ d hd, (T d hd).Correct) :
    (K.complete ht).code = .seq (.basic (First.preamble 0 (30+deg))) (wrap deg K.code) := rfl

theorem complete_price (K : Kernel deg k T) (ht : ∀ d hd, (T d hd).Correct) :
    (K.complete ht).A = 1+First.coefficient (30+deg)+
        (1+Return.coefficient (30+deg)+factor K.A K.b) ∧
      (K.complete ht).k = max 482 (max 1680 (power K.b)) := ⟨rfl,rfl⟩

variable {M : Strategy} (K : Kernel deg k M.tables) (hd : 40 ≤ deg)
    (E : Candidate.Expansion k M) (e : ℕ)

def service : PayloadImplementation (Rooted.channel deg hd) :=
  Frame.service hd E e (K.table M.tableCorrect)

theorem public_program (controller : Controller (Rooted.channel deg hd)) :
    let I := service K hd E e
    let C := combinedC controller.A I.C I.b * 2^(I.a*5*loglogUp 5) + 9
    let b := combinedExponent controller.k I.b
    ∀ n d (G H : SimpleGraph (Fin n)) (input : Bits),
      DegreeBound G d → DegreeBound H d → GraphEncoding G H input →
      GI.Answers (program deg k controller.code (wrap deg K.code) E.body)
        G H input (Budget C I.a b n d) :=
  Frame.public_program hd E e (K.table M.tableCorrect) controller

include K E e in
theorem uniform (controller : Controller (Rooted.channel deg hd)) : UniformGI :=
  Frame.uniform hd E e (K.table M.tableCorrect) controller

end GI.Graph.FirstPlans.Frame.Kernel
