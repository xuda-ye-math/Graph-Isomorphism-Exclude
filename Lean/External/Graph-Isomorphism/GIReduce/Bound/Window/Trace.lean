module

public import GIReduce.Bound.Window.Bridge
public import GraphIso.TM.Main

@[expose] public section

/-!
# A closed string solver execution

Substituting the verified Schreier–Sims programs into the entry and
the body removes every oracle call. The closed execution returns exactly
the data decoded by the direct adapter and has at most its charged cost.
-/

namespace GI.Faithful.Window.Closed

open GraphIso GraphIso.Main GraphIso.Cost GraphIso.Sims GraphIso.TM

abbrev inputType := GraphIso.Solver.Ty.input
abbrev outputType := Ty.answer Ty.unit

def solver : WfProc Signature.empty (hinstTy Ty.unit) outputType := qpSolver 192 181

def entry (var : Ty → Type) (x : var inputType) :
    Prog Signature.empty (hinstTy Ty.unit,outputType) var outputType :=
  (mainEntry Ty.unit var x).subst ssImpl

theorem entry_wf {v w : Ty → Type} (x : v inputType) (y : w inputType) :
    Prog.Wf true [⟨inputType,x,y⟩] (entry v x) (entry w y) :=
  (miniEntry_wf (D := Ty.unit) x y).subst ssImpl_wf

variable (q : Task)

def input : inputType.denote :=
  ((Bridge.colours q,Bridge.colours q),Bridge.mask q.n,
    PermData.ofPerm q.shift,q.n,Bridge.generators q)

def output : outputType.denote := (Bridge.procedure.result q Bridge.certified).1

def encode := ser inputType (input q)
def answer := ser outputType (output q)

theorem decode : Bridge.decode q (output q) = (Bridge.algorithm.run q).1 := rfl

theorem correct : q.Valid (Bridge.decode q (output q)) := Bridge.correct q

theorem valid_output (P : Bridge.Procedure) (h : P.Certificate) :
    Bridge.Proper q (P.result q h).1 ∧ Bridge.Short q (P.result q h).1 := by
  obtain ⟨c,hc⟩ := (show P.Certificate from h)
  obtain ⟨z,hr,ho,hs⟩ := hc q
  have he : (P.result q h).1 = z := (Bridge.observed_eq _ _ _ _ hr).1
  rw [he]
  exact ⟨ho,hs⟩

theorem proper : Bridge.Proper q (output q) ∧ Bridge.Short q (output q) :=
  valid_output q Bridge.procedure Bridge.certified

theorem substitute (A B : ℕ) (x : inputType.denote) (z : outputType.denote)
    (tr : Trace (groupSig Ty.unit)) (n : ℕ)
    (h : Runs ssCtx.O (mainBody (thrQP A B) Ty.denote) (mainEntry Ty.unit Ty.denote x) z tr ∧
      Trace.CallsSatisfy ssCtx.Pre tr ∧ n = Trace.cost ssCtx.B tr) :
    ∃ tr' : Trace Signature.empty,
    Runs Ctx.empty.O ((qpSolver A B).proc Ty.denote) (entry Ty.denote x) z tr' ∧
      tr'.localCost ≤ n := by
  obtain ⟨hr,hp,rfl⟩ := h
  obtain ⟨tr',hr',hc'⟩ := Runs.subst ssImpl_implements hr hp
  refine ⟨tr',hr',?_⟩
  rw [Trace.cost_empty] at hc'
  exact hc'

theorem execution : ∃ tr : Trace Signature.empty,
    Runs Ctx.empty.O (solver.proc Ty.denote) (entry Ty.denote (input q)) (output q) tr ∧
      tr.localCost ≤ (Bridge.algorithm.run q).2 :=
  substitute 192 181 (input q) (output q) (Bridge.procedure.result q Bridge.certified).2
    (Bridge.algorithm.run q).2 (Bridge.realized q)

theorem compile (x : inputType.denote) (z : outputType.denote)
    (tr : Trace Signature.empty)
    (hr : Runs Ctx.empty.O (solver.proc Ty.denote) (entry Ty.denote x) z tr) :
    Nonempty (Turing.TM2OutputsInTime (toFinTM2 (mainProg solver entry) .inp .out)
      (ser inputType x) (some (ser outputType z))
      (mainPoly solver entry tr.localCost (ser inputType x).length
        (ser outputType z).length + 1)) :=
  ⟨main_tm solver entry entry_wf Ctx.empty.O (x := x) (v := z) (tr := tr) hr⟩

theorem machine : ∃ tr : Trace Signature.empty,
    Runs Ctx.empty.O (solver.proc Ty.denote) (entry Ty.denote (input q)) (output q) tr ∧
    tr.localCost ≤ (Bridge.algorithm.run q).2 ∧
    Nonempty (Turing.TM2OutputsInTime (toFinTM2 (mainProg solver entry) .inp .out)
      (encode q) (some (answer q))
      (mainPoly solver entry tr.localCost (encode q).length (answer q).length + 1)) := by
  obtain ⟨tr,hr,hc⟩ := execution q
  exact ⟨tr,hr,hc,compile (input q) (output q) tr hr⟩

end GI.Faithful.Window.Closed
